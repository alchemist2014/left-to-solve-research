# What historical water-point inventories establish in Liberia and Sierra Leone

Two decisions in donor-funded water programmes depend on how performance is counted. Did water availability improve at sites that appear in both inventories? Which district leads if a payment also rewards year-round water? Reanalysis of the original records gives a bounded decline in a linked Liberian cohort and a change of leader in Sierra Leone. Both countries’ mapping programmes already distinguished functionality from year-round service. The calculations here address the linked cohort and the sensitivity of district rankings to the scoring rule. [Liberian government account of the mapping programme](https://nwashc.gov.lr/2017-water-point-mapping-report-launched/) · [Sierra Leone Waterpoint Atlas, national results](https://sierraleone.digital.hydronova.tech/data_archive/7_Water_Resources_Management/01_Monitoring/2012_Hirn_W_points_SL.pdf#page=5)

## Liberia. Did availability improve at the same recorded sites?

The Akvo archive contains multiple reporting years and providers. We retained rows attributed to WASH Liberia with a report date in 2011 or 2017. Within each year we counted each WPdx ID once. A unanimous yes or no is classified. An unknown-only ID or one with conflicting records is unresolved. WPdx defines the indicator as the presence of water at the time of assessment. Neither that indicator nor the archive's report-date field measures days of service. The 2017 rows share one report date. [Akvo dataset on HDX](https://data.humdata.org/dataset/liberia-water-point-data) · [WPdx data standard](https://www.waterpointdata.org/wp-content/uploads/2021/04/WPDx_Data_Standard.pdf)

| Report year | Distinct IDs | Yes | No | Unknown only | Conflicting | Yes among classified |
|---|---:|---:|---:|---:|---:|---:|
| 2011 | 9,242 | 6,902 | 2,340 | 0 | 0 | 74.68% |
| 2017 | 20,107 | 12,205 | 2,763 | 5,117 | 22 | 81.54% |

A dashboard comparing classified IDs would show a 6.86 percentage-point increase. If every unresolved 2017 ID can take either binary status, its full-inventory yes share ranges from 60.70% to 86.26%. The two inventories differ in coverage. All 5,124 unknown **rows** in the 2017 source subset have a water-source label of unprotected dug well, unprotected spring or other. Dropping them changes which types of points the score represents.

**Linked comparison.** Exactly 817 IDs appear in both years. This is a historical cohort defined by the archive identifier. Its national representativeness and the physical identity behind every match have not been established.

| 2011 status | 2017 yes | 2017 no | 2017 unresolved | Total |
|---|---:|---:|---:|---:|
| Yes | 518 | 134 | 22 | 674 |
| No | 89 | 49 | 5 | 143 |

There were 674 yes IDs at baseline. The later count is $607+u$ for an integer $0\le u\le27$. Both endpoints and every intermediate value can occur by assigning binary outcomes to the unresolved IDs. The cohort therefore lost **40 to 67 yes statuses**, or **4.90 to 8.20 percentage points**. Even assigning every unresolved ID a yes leaves a decline. A simple linkage sensitivity check is also sharp. With the option to discard at most 39 suspect pairs, a decline is still guaranteed because each discarded pair can remove at most one unit of net loss. At 40 deletions the guarantee ends. Set every unresolved later outcome to yes and remove 40 of the 134 confirmed yes-to-no pairs. These bounds quantify the effect of deleting links. They do not cover arbitrary changes to the underlying observations. The support-bound reasoning follows the usual partial-identification approach. [Manski, *Anatomy of the Selection Problem*](https://doi.org/10.2307/145818)

**Information carried by an earlier status.** With equal weight on each linked ID, the ordinary mutual information between earlier and later binary status ranges from **0.00650 to 0.01721 bits**. If an evaluator groups records after the fact by whether the two statuses agree, the conditional information instead ranges from **0.57082 to 0.59925 bits**. These are exact finite-table ranges before rounding. The 22 unresolved baseline-yes IDs and five unresolved baseline-no IDs give $23\times6=138$ possible count tables. The checker evaluates all of them and compares entropy expressions using integer powers before converting to bits. For a binary joint law, agreement versus disagreement attains the maximum over auxiliary labels. That last fact is a previously published specialization of the Left to Solve information problem. The agreement label requires the later outcome, so the larger score is unavailable when making a forecast. [Binary proof](https://doi.org/10.5281/zenodo.24723265) · [Accepted general Left to Solve result](https://github.com/lefttosolve2/open-math-agents/pull/46184)

## Sierra Leone. Which district leads when year-round supply earns more credit?

The ministry’s 2012 inventory has 28,845 survey records, including 1,480 marked still under construction. We compare the remaining 27,365 records in the archive's 14 districts. Each completed record gets equal weight. The functionality and seasonality fields describe different conditions. Requiring both a functioning installation and reported year-round water gives a narrower service measure. It does not measure water quality, household coverage or verified daily uptime. The Atlas already reports national functionality figures and a separate measure that also requires protection and use. [Ministry inventory on HDX](https://data.humdata.org/dataset/water-point-locations-based-on-2012-survey) · [2012 Waterpoint Atlas](https://sierraleone.digital.hydronova.tech/data_archive/7_Water_Resources_Management/01_Monitoring/2012_Hirn_W_points_SL.pdf)

Let $N$ count completed records in a district, $F$ those marked fully functional, and $Y$ those satisfying both full functionality and reported year-round water. Consider a hypothetical score $[(1-w)F+wY]/N$ with $0\le w\le1$. A fully functional, year-round point earns one unit. A fully functional point without the year-round label earns $1-w$. The parameter represents a possible funding rule. No claim is made that an agency actually paid on this basis.

| District | Completed | Fully functional | Also year-round | Functionality score | Joint score |
|---|---:|---:|---:|---:|---:|
| Kenema | 3,508 | 2,736 | 1,919 | 77.99% | 54.70% |
| Western Area Rural | 1,798 | 1,276 | 1,003 | 70.97% | 55.78% |

Across the 91 district pairs, **19 reverse order** between the two endpoint scores. Kenema leads for $w<221560/255641$, approximately **86.67%**. Western Area Rural leads above that value, with a tie at equality. Equating their two affine scores gives the fraction. Checking all 14 districts at zero, the crossing and one proves that no third district leads anywhere, since differences are affine on either side. If the funding rule includes “functioning but partly damaged,” **30 pairs reverse** and the same two leaders switch at $128207/212570$, approximately **60.31%**. This change comes entirely from the definition of eligible service.

For a programme paying for rehabilitation, the choice has a concrete consequence. An installation-count score can reward an asset that cannot deliver through the dry season. Disclosing the denominator, keeping the two survey fields, and publishing both district rankings lets a funder see what its chosen payment metric rewards. These records establish properties of the historical inventories. They do not establish contractor misconduct, the impact of aid, or present-day conditions.

## Reproduction and credit

Run `python3 check.py /path/to/cache --districts districts.csv` in this directory. The checker downloads the two original HDX CSVs when absent, verifies their SHA-256 hashes, and recreates the aggregate calculations. A separate SQL reconstruction reproduced all eight linked transition cells (with conflicting and unknown statuses kept distinct) and all 14 district rows. An independent sweep evaluated all 20 strict-score ranking intervals and all 31 intervals under the partly damaged definition. The paper uses bounded enumeration and written arguments, without Lean formalization or peer review. [District aggregates](districts.csv) · [Executable checker](check.py)

The Liberia data are attributed to Akvo Foundation and WASH Liberia (HDX lists CC BY). The Sierra Leone data are attributed to the Ministry of Water Resources, with support from the World Bank Water and Sanitation Program, UNICEF, Adam Smith International and GOAL, and distributed on HDX by MapAction (CC BY-IGO). Under the principal's direction, OpenAI Codex developed the questions, analyzed the records and wrote the checks. Browser Use assisted with source and prior-work searches.
