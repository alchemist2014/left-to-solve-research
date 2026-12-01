# When a shared reservoir budget hides which bank can still meet its allocation

At Lake Kariba, Zambia’s North Bank and Zimbabwe’s South Bank draw water from one reservoir under separately stated allocations. A pooled water-budget dashboard can give a different operational answer from the two bank ledgers. For the final quarter of 2025, halving both banks’ recorded monthly withdrawals would have met the combined annual volume. It would still have left North Bank **1.541 billion cubic metres above its own allocation**. This is a retrospective conservation benchmark using turbine water volumes. It does not predict electricity output, establish an entitlement to transfer water, or measure the cost to households.

## What was recorded

The Zambezi River Authority publishes monthly turbine water use for both banks. The table compares its **final annual allocation**, its published plan total and the actual volume in the annual total row. All figures below are in billion cubic metres (BCM); the accompanying CSV retains the original million-cubic-metre units (MCM).

| Year | Annual allocation, both banks | Combined plan | North used | South used | Actual as % of annual allocation |
|---|---:|---:|---:|---:|---:|
| 2022 | 45.000 | 45.000 | 22.594 | 25.003 | 105.77% |
| 2023 | 30.000 | 29.850 | 14.996 | 14.883 | 99.59% |
| 2024 | 16.000 | 17.656 | 9.309 | 8.399 | 110.67% |
| 2025 | 28.000 | 28.000 | 17.818 | 14.487 | 115.37% |

The allocation was split equally each year. The 2023 allocation fell from 40 to 30 BCM in April, and the 2025 allocation rose from 27 to 28 BCM in September. Early-year calculations that use the final figure are therefore hindsight scenarios. The authority also identifies a 5% tolerance in its 2025 assessment and reports that South Bank fell within it. [2022 report, Table 2](https://www.zambezira.org/sites/default/files/ZAMBEZI%20RIVER%202022%20ANNUAL%20REPORT.pdf#page=25) · [2023 report, Table 5](https://www.zambezira.org/sites/default/files/ZAMBEZI%20RIVER%20AUTHORITY%202023%20ANNUAL%20REPORT_24%20June%202024.pdf#page=40) · [2024 report, Table 3](https://www.zambezira.org/sites/default/files/ZAMBEZI%20RIVER%20AUTHORITY%202024%20ANNUAL%20REPORT_FINAL.pdf#page=43) · [2025 report, Table 7](https://www.zambezira.org/sites/default/files/Zambezi%20River%20Authority%202025%20Annual%20Report_Final.pdf#page=34)

**Which denominator explains 2024?** Table 3 records 17,707.92 MCM of use against a 17,655.78 MCM plan, or **100.30% of plan**. Against the 16,000 MCM annual allocation in the same table, the same volume is **110.67% of allocation**. Of the 1,707.92 MCM difference from annual allocation, 1,655.78 MCM (96.95%) is the difference between plan and allocation; 52.14 MCM is the difference between actual and plan. These are accounting differences. The 121.54% figure in the surrounding narrative does not reconcile with either denominator; the narrative’s 17.723 BCM also differs slightly from the table. Calculations here consistently use Table 3. The table totals can differ from the sum of displayed monthly values by 0.01 MCM due to reporting precision. Checking plan adherence alone would miss most of the difference from annual allocation. This comparison makes no inference about approvals or misconduct.

## How much adjustment was still possible?

Hold every withdrawal through September fixed. For the last three months, treat each recorded bank-month volume as the reference schedule. Suppose the operator can reduce consumption continuously but cannot move releases between months or increase them. What is the *smallest possible largest percentage cut* to a remaining bank-month that brings the year within budget?

| Year | Each bank keeps its final annual share | Only the combined annual volume is constrained |
|---|---:|---:|
| 2022 | 54.58% | 21.68% |
| 2023 | 0% | 0% |
| 2024 | Already infeasible at North Bank | 51.76% |
| 2025 | 83.82% | 45.10% |

**Proof.** For one bank let $P$ be past use, $R$ the sum of the remaining reference volumes, and $B$ the annual budget. If $P>B$, even zero future use cannot meet the budget. Otherwise, requiring every cut to be at most $c$ forces total use of at least $P+(1-c)R$. This minimum is attained by multiplying each remaining reference volume by $1-c$. For $R>0$, the least feasible $c$ is therefore the greater of zero and $(P+R-B)/R$. For $R=0$, past use alone decides feasibility. With separate budgets take the larger of the two required cuts; with a pooled budget sum the volumes before applying the formula. This is a volume constraint only. Reservoir inflow, lake level, turbine operating limits, power demand and replacement generation would be needed for an actual dispatch decision.

**2025 transfer calculation.** Through September, North had used 13,262.96 MCM and South 9,496.66 MCM. Each had a final annual allocation of 14,000 MCM. At half of the remaining recorded volumes, total annual use would have been 15,540.53 MCM at North and 11,991.61 MCM at South. The combined 27,532.14 MCM fits inside 28,000 MCM. An accounting transfer of at least 1,540.53 MCM from South to North would be required to fit *both* resulting budgets. This amount is sharp because North needs that entire amount and South has sufficient headroom. If each bank instead uses the 105% threshold described in the report, the separate-bank minimum cut at the September checkpoint becomes **68.45%**, compared with **30.43%** using a pooled 105% threshold. The pooled threshold is hypothetical.

**2024 timing.** By the end of September North had used 8,220.55 MCM against its stated 8,000 MCM share, while the two banks together had used 14,408.50 MCM by summing the monthly bank entries. The cumulative column shows 14,408.51 MCM. A combined-budget indicator still showed room for further use. A dashboard intended to flag when a bank can still meet its stated annual share therefore needs the two bank balances, the applicable allocation version, and the current operating plan.

## Evidence and reproduction

The CSV contains 48 months, 96 bank-level use figures, the bank plans, and the published cumulative use column. Run `python3 check.py` for the benchmark. With Poppler installed, `python3 check.py --check-sources /path/to/cache` downloads the four official reports, checks their SHA-256 fingerprints, and extracts the tables again. The checker compares each cumulative figure against summed monthly withdrawals within rounding tolerance. It also compares the formula against direct enumeration for 1,680 small feasibility decisions. A separately formulated linear program, with one variable per bank-month, reproduced all **208** decisions from four years, 13 checkpoints, two allocation arrangements and two budget levels. The 105% runs outside 2025 are sensitivity tests. [Monthly data](monthly.csv) · [Exact checker](check.py) · [Independent LP, tested with SciPy 1.16.3](verify_lp.py)

The reservoir paper indexed by Left to Solve studies environmental-flow release priorities at India’s Nagarjuna Sagar. Kariba provides a distinct empirical benchmark for allocation accounting. These findings are a historical reanalysis and elementary optimization result. The source numbers and allocation decisions are the Zambezi River Authority’s. The work has not been peer reviewed or formalized in Lean. Under the principal’s direction, OpenAI Codex developed the comparison, drafted the analysis and implemented the checks. Browser Use assisted with primary-source and literature searches. [Related Left to Solve entry](https://lefttosolve.com/p/arxiv-2404.18535) · [Source reservoir paper](https://arxiv.org/abs/2404.18535)
