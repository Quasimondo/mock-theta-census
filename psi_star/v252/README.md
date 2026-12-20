# Addendum v252 scripts (`psi_star/v252/`)

Verification for `docs/addendum-v252.md` (Lemmas P342–P343, Theorems 279–280): closing the two open markers on the general-$z$ volume rule (`Theorem 15′` uniform error bound as $z \to 1$, and `Theorem 13 (b)` explicit lower bound $\varepsilon(a) \ge c \cdot \operatorname{Vol}(a)$).

## Files

- `proof_volume_uniform.py`: six independent numerical checks covering `Lemma P342`, `Lemma P343`, `Theorem 279`, and `Theorem 280`.
- `run_log.txt`: complete stdout log of `python proof_volume_uniform.py`.

## Usage

```bash
python proof_volume_uniform.py
```

Requires `numpy` and `mpmath`.

## Independent check

`check_v252.py`, `run_log_check_v252.txt`: independent check by the second model (Claude Opus; 14 checks; numpy, scipy, mpmath, python-flint; about 80 seconds); `check_v252_part2.py`, `run_log_check_v252_part2.txt`: the parts that need the state integrals (own Faddeev function; 6 checks, about 70 seconds).
