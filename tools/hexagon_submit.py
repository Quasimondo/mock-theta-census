#!/usr/bin/env python3
"""Upload a paper to Hexagon (hexagonmath.org) through its submission API, up to the preview.

Tested up to the preview on 20 Dec 2026 (BLR k = 1 paper): draft, upload, expansion and compilation all work.
New version of a published paper: add --revise (first used on 30 Dec 2026, z-family Part III v2; needs the
published draft id as "draft" in .hexagon-state.json; it clears the carried-over files and re-sends the metadata).
--commit has not been used yet. The script prints every answer and stops at the first refusal. A draft expires
after 24 hours; then delete .hexagon-state.json in the paper's folder and start again.

The token is read from the environment, never from a file or the command line:
    export HEXAGON_TOKEN=...        (an account-issued credential with submissions:write)
    python3 tools/hexagon_submit.py papers/irrationality-exponents
The folder must hold hexagon-metadata.json and hexagon-submission.zip (main.tex at the top level).

It creates (or resumes) a private draft, uploads the ZIP, expands it, chooses main.tex and asks for a preview.
The declarations (humanUnderstanding, correctnessConfirmed, communityInterestConfirmed, citationsConfirmed)
must be set by the author in hexagon-metadata.json before anything is sent: the API takes no draft without them,
and this script does not set them. It does NOT commit. Committing queues the paper for screening and publication
and also needs rightsConfirmed; then:  python3 tools/hexagon_submit.py <folder> --commit
"""
import json, os, pathlib, sys, time, uuid, urllib.request, urllib.error

BASE = "https://hexagonmath.org"


def call(method, path, body=None, raw=None, headers=None):
    h = {"Authorization": "Bearer " + os.environ["HEXAGON_TOKEN"], "Accept": "application/json",
         "User-Agent": "mock-theta-research/1.0"}   # Cloudflare refuses the default Python-urllib one (error 1010)
    data = None
    if body is not None: data = json.dumps(body).encode("utf-8"); h["Content-Type"] = "application/json"
    if raw is not None: data = raw; h["Content-Type"] = "application/octet-stream"
    h.update(headers or {})
    req = urllib.request.Request(BASE + path, data=data, method=method, headers=h)
    try:
        with urllib.request.urlopen(req, timeout=120) as r: txt = r.read().decode("utf-8", "replace"); code = r.status
    except urllib.error.HTTPError as e:
        txt = e.read().decode("utf-8", "replace"); code = e.code
    print("%s %s -> %s" % (method, path, code)); print("   " + txt[:1500])
    if code >= 400: sys.exit("stopped: the server refused this step")
    try: return json.loads(txt)
    except ValueError: return {}


def find(obj, names):
    """First value under one of the key names, anywhere in the answer."""
    if isinstance(obj, dict):
        for n in names:
            if n in obj and isinstance(obj[n], (str, int)): return obj[n]
        for v in obj.values():
            r = find(v, names)
            if r is not None: return r
    if isinstance(obj, list):
        for v in obj:
            r = find(v, names)
            if r is not None: return r
    return None


def main():
    if "HEXAGON_TOKEN" not in os.environ: sys.exit("set HEXAGON_TOKEN in the environment first")
    folder = pathlib.Path(sys.argv[1]); commit = "--commit" in sys.argv
    meta = json.loads((folder / "hexagon-metadata.json").read_text(encoding="utf-8"))
    # the form calls this field "name", the API "model"
    meta["aiSystems"] = [{("model" if k == "name" else k): v for k, v in s.items()} for s in meta.get("aiSystems", [])]
    state_file = folder / ".hexagon-state.json"            # not committed: holds the draft id of this machine
    state = json.loads(state_file.read_text()) if state_file.exists() else {"key": str(uuid.uuid4())}
    if commit:
        need = [k for k in ("correctnessConfirmed", "communityInterestConfirmed", "citationsConfirmed", "rightsConfirmed") if meta.get(k) is not True]
        if need or meta.get("humanUnderstanding") not in ("all", "some", "none"):
            sys.exit("not committing: set humanUnderstanding and the confirmations %s in hexagon-metadata.json yourself" % need)
        if "draft" not in state: sys.exit("no draft yet: run without --commit first and look at the preview")
        call("PATCH", "/api/v1/submissions/%s" % state["draft"], body=meta)
        call("POST", "/api/v1/submissions/%s/commit" % state["draft"])
        return
    need = [k for k in ("correctnessConfirmed", "communityInterestConfirmed", "citationsConfirmed") if meta.get(k) is not True]
    if need or meta.get("humanUnderstanding") not in ("all", "some", "none"):
        sys.exit("The API takes no draft without the author's declarations. Set humanUnderstanding (all, some or none) and %s "
                 "in hexagon-metadata.json yourself; this script does not set them for you." % (need or "the confirmations"))
    draft_meta = dict(meta)
    if "--revise" in sys.argv:
        # New version of a published paper (used first on 30 Dec 2026 for hexagon:2612.11533v2).
        # POST /submissions/<published draft>/revise opens a revision draft that keeps the identifier;
        # it starts with the files of the public version and with blank 'comments', so those files are
        # removed (the archive first, which takes its expanded files with it) and the metadata is sent again.
        if "revision" not in state:
            if "draft" not in state: sys.exit("--revise needs the draft id of the published version in .hexagon-state.json")
            r = call("POST", "/api/v1/submissions/%s/revise" % state["draft"])
            new = find(r, ["draftId"])
            if not new: sys.exit("could not find the revision draft id in the answer above")
            state["published_draft"] = state["draft"]; state["draft"] = new; state["revision"] = True
            state_file.write_text(json.dumps(state))
        d = state["draft"]
        r = call("GET", "/api/v1/submissions/%s" % d)
        ups = sorted(r.get("uploads", []), key=lambda u: u.get("kind") != "source-archive")
        for u in ups:
            left = [x["id"] for x in call("GET", "/api/v1/submissions/%s" % d).get("uploads", [])]
            if u["id"] in left: call("DELETE", "/api/v1/submissions/%s/uploads/%s" % (d, u["id"]))
        call("PATCH", "/api/v1/submissions/%s" % d, body=draft_meta)
    if "draft" not in state:
        r = call("POST", "/api/v1/submissions", body=draft_meta, headers={"Idempotency-Key": state["key"]})
        state["draft"] = find(r, ["draftId", "id"])
        if not state["draft"]: sys.exit("could not find the draft id in the answer above")
        state_file.write_text(json.dumps(state))
    d = state["draft"]
    z = (folder / "hexagon-submission.zip").read_bytes()
    r = call("POST", "/api/v1/submissions/%s/uploads" % d, body={"kind": "source-archive", "filename": "hexagon-submission.zip",
             "relativePath": "hexagon-submission.zip", "contentType": "application/zip", "sizeBytes": len(z)})
    u = find(r, ["uploadId", "id"])
    if not u: sys.exit("could not find the upload id in the answer above")
    call("PUT", "/api/v1/submissions/%s/uploads/%s/parts/1" % (d, u), raw=z)
    call("POST", "/api/v1/submissions/%s/uploads/%s/complete" % (d, u))
    call("POST", "/api/v1/submissions/%s/uploads/%s/expand" % (d, u))
    call("POST", "/api/v1/submissions/%s/uploads/%s/entry-point" % (d, u), body={"relativePath": "main.tex"})
    call("POST", "/api/v1/submissions/%s/preview" % d)
    for _ in range(12):
        time.sleep(10)
        r = call("GET", "/api/v1/submissions/%s/preview" % d)
        if str(find(r, ["status", "state"])).lower() in ("ready", "succeeded", "success", "done", "failed", "error"): break
    print("Draft %s is private. Look at the preview (GET /api/v1/submissions/%s/preview/pdf and /preview/log), then decide about --commit." % (d, d))


if __name__ == "__main__":
    main()
