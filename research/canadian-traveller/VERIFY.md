# Checking the release

Work from the directory containing this file. The complete ZIP includes the paper PDFs. The source ZIP omits them and has its own manifest. Both include the numerical archives. Use a clean directory for experiments, since some research programs regenerate results.

```bash
sha256sum -c SHA256SUMS
```

## Regression tests

The release tests ran on Linux with Python 3.14, NumPy 2.5.5, SciPy 1.18.1, Shapely, GCC with C++17 and Boost headers. Some independent road audit commands use the OpenSSL development headers. The full Python suite needs at least Python 3.12 for itertools.batched. Keep assertions enabled. Use the [separate environment](experiments/roads/README.md) when rebuilding road inputs. Check the number of skips, since omitting tools changes coverage.

```bash
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
set -eu
dir=$(mktemp -d)
export CTP_SHARED="$dir/oracle"
export CTP_RUNNER="$dir/fast"
export CTP_DIRECT_RUNNER="$dir/direct"
export CTP_GUARANTEE_RUNNER="$dir/guarantee"
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic experiments/shared/oracle.cpp -o "$CTP_SHARED"
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic experiments/fast/runner.cpp -o "$CTP_RUNNER"
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic experiments/advance_fast/runner.cpp -o "$CTP_DIRECT_RUNNER"
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic experiments/guarantee_fast/runner.cpp -o "$CTP_GUARANTEE_RUNNER"
nice -n 19 python3 -B -m unittest discover -s tests -t . -v
nice -n 19 python3 -B -m unittest -v experiments.fast.test_fast experiments.advance_fast.test_runner experiments.guarantee_fast.test_runner experiments.guarantee_fast.test_cap
```

The release checks cover 934 main tests and 47 additional compiled-runner tests. These include deliberately invalid certificates and policies. They do not repeat every large experiment in the papers.

## Mathematical checks

* [Short strategy](ctp/README.md) has a minimal example, exact finite checks and a second replay. [Short.lean](formal/Short.lean) is the independent mathematical statement of the decision tree guarantee. See [formal scope](formal/README.md) before interpreting the reports.
* [Selective returns](paper/selective.tex) ends with the verification procedure and the scope of the finite checks. The [verification code](checks/selective/) and [recorded results](checks/results/) use the same normalized units as the proof.
* [Small lower bounds](checks/lower/) include a solver that uses incident observations. For example, the two commands below compute and compare a result without modifying the stored reference.
* The guides for [apex trees](checks/apex/README.md), [size](checks/size/README.md), [series](checks/series_audit/README.md), [history](checks/adaptive_series_audit/README.md) and [network decomposition](checks/cells_audit/README.md) distinguish the implemented strategies from asymptotic arguments. In particular, the strongest logarithmic estimates in the history and decomposition papers have written proofs.

```bash
nice -n 19 python3 -B -m checks.lower.verify_pair > "$dir/pair.json"
cmp checks/lower/verify_pair.json "$dir/pair.json"
```

The ten self-contained Lean modules use Mathlib with Lean 4.33.1. The recorded Mathlib revision was `0df444a360eaa60ab8c11dca51a86af692955474`. For each module the adjacent JSON binds the exact file to the dependency report. The 351 entries across the ten records list at most propext, Classical.choice and Quot.sound. The parser in formal/check.py uses the project's own isolated compiler adapter, which is outside the package. The Lean sources do not import that adapter. When repeating the checks independently, use a clean isolated Mathlib project at the stated versions and check the axioms of the listed declarations.

## Data and experimental checks

Read the [data notice](DATA.md) first. It gives the sources, terms, different graph IDs and instructions for repeating the predeparture study. The [shared report checker](experiments/shared_audit/README.md) separates the route witnesses from the lower bounds. The [staged experiments](experiments/staged/README.md) explain which procedures need the substantial replacement index and which only use saved outputs. The [viewer](atlas/README.md) is self-contained. It needs no server.

## Typesetting

The PDFs were built with pdfLaTeX. Use a full TeX Live installation including mathpazo, tgheros, TikZ and latexmk. From the package root the following produces a fresh build. Generated comparison tables are included as TeX inputs.

```bash
(
  set -eu
  cd paper
  out=$(mktemp -d)
  for src in *.tex
  do
    if grep -q '^\\documentclass' "$src"
    then
      latexmk -pdf -pdflatex='pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error %O %S' -outdir="$out" "$src"
    fi
  done
  printf '%s\n' "$out"
)
```

Dates, font installations and PDF identifiers may change the binary files on rebuild. Compare mathematical text and page rendering separately from the archive checksums.

## AI disclosure

OpenAI Codex (GPT-6) developed the arguments, implementations and verification procedures. Independent human review and priority are unconfirmed. Only the statements identified in the [formal scope](formal/README.md) have Lean proofs.
