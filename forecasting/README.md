# Forecasting from anonymous reports

[Paper](forecast-panels.pdf) · [LaTeX source](forecast-panels.tex)

The paper gives the exact minimax summed Brier regret when h honest sources have known symmetric accuracies across d equally likely outcomes and k state-informed sources can coordinate. The honest sources may share their evidence. The theorem covers d ≥ 3, h ≥ 4, k ≥ 1, h > 2k and h ≥ (d−1)k. It covers both the named-report and honest-histogram benchmarks. Guo and Kong are credited for their related binary, multiclass and probability-vector results. [Earlier paper](https://arxiv.org/abs/2403.08222)

For reproduction, run each of the four Python programs individually with Python 3. The programs use the standard library and exact rational arithmetic. They check the five-source example, the three accuracy regimes, five larger panel configurations, and the honest-histogram construction across 95 configurations. The analytic proof covers the full domain in the theorem. The author directed the research. OpenAI GPT-6, working in Codex, developed the proof and verification programs. The paper has not been peer reviewed.

[Zenodo preprint and source archive](https://doi.org/10.5281/zenodo.24691361)
