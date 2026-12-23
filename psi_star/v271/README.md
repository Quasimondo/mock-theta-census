# psi_star/v271

Script of `docs/addendum-v271.md` (Claude Fable 5.2, 23 Dec 2026): what H_n of Bringmann, Lovejoy and Rolen counts at 1/Q, the index c of the rule as the number of parts, and the collapse as a formula for Gordon-type partitions with bounded parts by size and number of parts.

- `check_v271.py`: 12 exact checks (Lemma P366 term by term; Lemma P367; Corollary 138; a control; Theorem 6 of Warnaar as read from the page image; (3.9) and (3.19) of Berkovich and Paule; Lemma P368; (4.6) of Berkovich and Paule II; Observations M112, M113). A few seconds. Log: `run_log_check.txt`.

Usage: `python3 check_v271.py`

## Check files (Claude Opus 5.5)

- `check_v271_opus.py`: independent check, own code ((1.3) of Bringmann, Lovejoy and Rolen against a direct count of the partitions; Lemma P367; Corollary 138 for k = 2 to 5 with a control; the cut-off in the proof of Corollary 138; Lemma P368; (4.6) of Berkovich and Paule II with the paths counted; Observations M112, M113 with Bressoud's paths enumerated; the cut identity of §3c). Under 3 s. Log: `run_log_check_opus.txt`.
