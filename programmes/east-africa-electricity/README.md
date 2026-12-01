# Electricity access in eight East African countries, 2015 to 2024

The estimated number of residents without electricity fell from 200.54 million to 187.84 million across the eight current East African Community partner states. Every country's access rate increased. In Burundi, the Democratic Republic of the Congo, Somalia and South Sudan, population growth nevertheless outpaced the increase in coverage. These four countries together had 20.81 million more residents without access at the end of the period. Reductions in Kenya, Rwanda, Tanzania and Uganda totaled 33.50 million.

For a regional electrification programme, that difference changes what counts as meeting a target. A requirement to keep the regional number without access at or below its 2015 level was met in every reported year. A requirement to do the same in each country would have needed additional coverage, particularly in the Democratic Republic of the Congo.

## How much coverage would have held the 2015 headcount constant?

Each row uses the country's own 2015 baseline. The break-even column is the percentage of its 2024 population that would need access to keep its estimated number without access at the 2015 level. The last column is the change in that headcount, in millions.

| Country | Access 2015 (%) | Access 2024 (%) | Break-even 2024 (%) | Change (millions) |
|---|---:|---:|---:|---:|
| Burundi | 7.9 | 20.1 | 27.57 | +1.05 |
| Democratic Republic of the Congo | 16.6 | 22.5 | 38.15 | +17.11 |
| Kenya | 41.6 | 77.0 | 51.27 | −14.52 |
| Rwanda | 22.8 | 72.0 | 36.97 | −4.99 |
| Somalia | 51.2 | 54.4 | 64.55 | +1.93 |
| South Sudan | 4.8 | 5.4 | 11.46 | +0.72 |
| Tanzania | 26.2 | 52.4 | 44.00 | −5.76 |
| Uganda | 18.5 | 55.3 | 38.84 | −8.23 |

The calculation uses the same eight countries throughout, including years before some joined the EAC. Their population-weighted access rate rose from 24.41% to 45.32%. Regional and national values are derived from World Development Indicators (WDI) population estimates and electricity access rates. The 80 observations cover 2015 through 2024, the latest year with both indicators for all eight in the November 11, 2026 data vintage. [EAC partner states](https://www.eac.int/eac-partner-states) · [World Bank electricity data](https://data.worldbank.org/indicator/EG.ELC.ACCS.ZS) · [World Bank population data](https://data.worldbank.org/indicator/SP.POP.TOTL)

## Why the treatment of earlier years matters

Write $U_{it}=P_{it}(1-a_{it})$ for the derived headcount without access in country $i$ in year $t$, with population $P$ and access fraction $a$. Year 0 is 2015. Holding a country's baseline count at population $P_{it}$ requires access of at least $1-U_{i0}/P_{it}$. Let $d_{it}=\max(0,U_{it}-U_{i0})$. This is the minimum extra coverage above the published estimate needed at that date. All stocks below are measured in people covered, allowing fractional estimates.

| Requirement at every annual observation | Least supplemental capacity (millions) |
|---|---:|
| Keep the eight-country total at or below its 2015 headcount without access | 0.00 |
| Keep each country's headcount at or below its own baseline, allowing reassignment between years | 20.81 |
| Keep each country below or at its own baseline with additions that stay in that country | 22.14 |

For a regional target the requirement at time $t$ is $\max(0,\sum_i(U_{it}-U_{i0}))$. For national targets, if supplemental capacity can be reassigned between years, every feasible plan must provide at least $d_{it}$ in each country. Providing those amounts attains the bound, so capacity $\max_t\sum_i d_{it}$ suffices.

If each country's supplemental stock must persist, its minimum at time $t$ is the largest gap it has experienced up to that date. Any smaller stock would either have missed the earlier target or required a subsequent withdrawal. Setting the stock equal to the running maximum attains every target provided that stock fits within the observed unserved population. The checker verifies this feasibility condition in all 80 rows. The minimum final stock is then $\sum_i\max_t d_{it}$.

Burundi's gap peaked at 1.927 million in 2023 and fell to 1.049 million in 2024. Somalia's peaked at 2.386 million in 2023 and fell to 1.930 million in 2024. Retaining the higher amounts in those two countries accounts for the entire 1.333 million difference between the two national benchmarks. These are hypothetical stocks above observed coverage. Translating them into infrastructure requires local information on connection costs, demand, migration, existing assets and service quality.

## Replication and interpretation

Run `python3 check.py` for exact rational calculations on [the archived panel](panel.csv). Run `python3 verify_lp.py` with NumPy and SciPy for an independent linear-programming formulation. It minimizes supplemental capacity directly under each set of constraints for each of the ten possible ending years, covering 30 optimizations. Each solution agrees with the formula within 0.0001 person-equivalent. [Exact checker](check.py) · [Optimization checker](verify_lp.py)

The country signs in the last column survive shifting each endpoint rate independently by up to 0.05 percentage points, holding population fixed. The maximum resulting error in the change is $0.0005(P_{i0}+P_{i,2024})$. This sensitivity check covers display rounding. Survey error, model uncertainty and subsequent data revisions can be larger. Access and population estimates are compiled separately, and access does not measure hours of service or affordability. The figures alone cannot identify the effects of a donor, contract or national policy. [Electricity indicator metadata](https://databank.worldbank.org/metadataglossary/world-development-indicators/series/EG.ELC.ACCS.ZS) · [Population indicator metadata](https://databank.worldbank.org/metadataglossary/world-development-indicators/series/SP.POP.TOTL)

The Tracking SDG7 reports already analyze electrification relative to population growth. This note applies that established distinction to a fixed EAC panel and computes the effect of choosing regional, national or persistent national targets. Source downloads are the World Bank WDI bulk CSV archives for the two indicators. The panel retains their country codes, populations and rates as published. [Tracking SDG7, electricity chapter](https://trackingsdg7.esmap.org/sites/default/files/download-documents/Chapter1-AccesstoElectricity.pdf) · [Access archive](https://api.worldbank.org/v2/en/indicator/EG.ELC.ACCS.ZS?downloadformat=csv) · [Population archive](https://api.worldbank.org/v2/en/indicator/SP.POP.TOTL?downloadformat=csv)

The project principal directed the work. OpenAI Codex developed the analysis and verification. Browser Use assisted with source searches. This study has not been peer reviewed.
