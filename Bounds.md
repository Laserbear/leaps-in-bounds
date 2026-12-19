# Finite book Ramsey results

The comparison uses the [registry at 0663039f](https://github.com/daniel-munro/leaps-in-bounds/tree/0663039f52af9aaa795ac1ba34be2afeb3bd437f). It covers 67 distinct pairs with 51 stronger lower endpoints and 38 stronger upper endpoints. In 15 rows the bounds agree. Only the strongest endpoint on each side is counted. The earlier upper bound of 44 for the three-page book against twenty pages is already superseded.

The snapshot lists 155 pairs, of which 82 had different upper and lower bounds. The sum of upper minus lower bounds over all 155 pairs was 389. Applying this table reduces the sum to 189, a decrease of 200. This counts eliminated integer possibilities and gives each step the same weight. The comparison includes submissions awaiting review.

The first column gives the numbers of pages. The last two columns link to evidence for each improved endpoint. A dash means that the snapshot already had that endpoint. The 43 and 47 upper bounds for books differing by three pages are applications of NeoKazuya’s earlier work. For the graph sources and search methods see [the graph certificates](https://github.com/daniel-munro/leaps-in-bounds/pull/588).

| Pages | Earlier interval | Result | Lower evidence | Upper evidence |
|---|---:|---:|---|---|
| [2, 14](https://leapsinbounds.org/constants/book-ramsey-2-14/) | 31–33 | **31** | — | [Lean](lean/BookExtension/Moment2S14N31.lean) |
| [2, 15](https://leapsinbounds.org/constants/book-ramsey-2-15/) | 33–35 | **33** | — | [Lean](lean/BookExtension/Moment2S15N33.lean) |
| [2, 16](https://leapsinbounds.org/constants/book-ramsey-2-16/) | 35–37 | **35** | — | [Lean](lean/BookExtension/Density35.lean) |
| [2, 17](https://leapsinbounds.org/constants/book-ramsey-2-17/) | 37–39 | **37** | — | [Lean](lean/BookExtension/Density37.lean) |
| [2, 18](https://leapsinbounds.org/constants/book-ramsey-2-18/) | 39–41 | **39** | — | [Lean](lean/BookExtension/Density39.lean) |
| [2, 19](https://leapsinbounds.org/constants/book-ramsey-2-19/) | 41–43 | **41** | — | [Lean](lean/BookExtension/Families.lean) |
| [2, 20](https://leapsinbounds.org/constants/book-ramsey-2-20/) | 43–45 | **43** | — | [Lean](lean/BookExtension/Families.lean) |
| [3, 12](https://leapsinbounds.org/constants/book-ramsey-3-12/) | 28–32 | **29** | [Graph](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-12-lower-29.yml) | [Lean](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-12-upper-29.yml) |
| [3, 13](https://leapsinbounds.org/constants/book-ramsey-3-13/) | 30–35 | **31** | [Graph](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-13-lower-31.yml) | [Lean](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-13-upper-31.yml) |
| [3, 14](https://leapsinbounds.org/constants/book-ramsey-3-14/) | 31–37 | 32–33 | [Graph](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-14-lower-32.yml) | [Lean](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-14-upper-33.yml) |
| [3, 15](https://leapsinbounds.org/constants/book-ramsey-3-15/) | 33–39 | 34–35 | [Graph](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-15-lower-34.yml) | [Lean](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-15-upper-35.yml) |
| [3, 16](https://leapsinbounds.org/constants/book-ramsey-3-16/) | 35–41 | **37** | [Graph](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-16-lower-37.yml) | [Lean](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-16-upper-37.yml) |
| [3, 17](https://leapsinbounds.org/constants/book-ramsey-3-17/) | 38–43 | **38** | — | [Lean](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-17-upper-38.yml) |
| [3, 18](https://leapsinbounds.org/constants/book-ramsey-3-18/) | 39–45 | 39–40 | — | [Lean](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-18-upper-40.yml) |
| [3, 19](https://leapsinbounds.org/constants/book-ramsey-3-19/) | 41–47 | 41–42 | — | [Lean](https://github.com/daniel-munro/leaps-in-bounds/blob/3b7352a1cb1d744586404448e49373862d1bb6f6/certificates/book-ramsey/book-ramsey-3-19-upper-42.yml) |
| [3, 20](https://leapsinbounds.org/constants/book-ramsey-3-20/) | 43–50 | **43** | — | [Lean](three/lean/BookTwenty.lean) |
| [4, 12](https://leapsinbounds.org/constants/book-ramsey-4-12/) | 29–34 | 31–33 | [Graph](lean/BookExtension/GraphOrbit4S12N30.lean) | [Lean](lean/BookExtension/Finite.lean) |
| [4, 13](https://leapsinbounds.org/constants/book-ramsey-4-13/) | 31–36 | 33–35 | [Graph](lean/BookExtension/GraphVT32D12L27919.lean) | [Lean](lean/BookExtension/Finite.lean) |
| [4, 14](https://leapsinbounds.org/constants/book-ramsey-4-14/) | 32–38 | 34–37 | [Graph](lean/BookExtension/GraphVT33D12L663.lean) | [Lean](lean/BookExtension/Finite.lean) |
| [4, 15](https://leapsinbounds.org/constants/book-ramsey-4-15/) | 34–41 | 36–39 | [Graph](lean/BookExtension/GraphOrbit4S15N35.lean) | [Lean](lean/BookExtension/Finite.lean) |
| [4, 16](https://leapsinbounds.org/constants/book-ramsey-4-16/) | 36–43 | 38–40 | [Graph](lean/BookExtension/GraphOrbit4S16N37.lean) | [Lean](lean/BookExtension/DensityM4S16N40.lean) |
| [4, 17](https://leapsinbounds.org/constants/book-ramsey-4-17/) | 39–45 | 39–42 | — | [Lean](lean/BookExtension/Finite.lean) |
| [4, 18](https://leapsinbounds.org/constants/book-ramsey-4-18/) | 39–47 | 41–44 | [Graph](lean/BookExtension/GraphOrbit4S18N40.lean) | [Lean](lean/BookExtension/Finite.lean) |
| [4, 19](https://leapsinbounds.org/constants/book-ramsey-4-19/) | 43–49 | 43–46 | — | [Lean](lean/BookExtension/Finite.lean) |
| [4, 20](https://leapsinbounds.org/constants/book-ramsey-4-20/) | 44–51 | 44–48 | — | [Lean](lean/BookExtension/Finite.lean) |
| [5, 14](https://leapsinbounds.org/constants/book-ramsey-5-14/) | 37–40 | 37–39 | — | [Lean](lean/BookExtension/DensityM5S14N39.lean) |
| [5, 15](https://leapsinbounds.org/constants/book-ramsey-5-15/) | 37–42 | 38–41 | [Graph](lean/BookExtension/GraphOrbit5S15N37.lean) | [Lean](lean/BookExtension/DensityM5S15N41.lean) |
| [5, 16](https://leapsinbounds.org/constants/book-ramsey-5-16/) | 38–44 | 40–43 | [Graph](lean/BookExtension/GraphVT39D14L3911.lean) | [Lean](lean/BookExtension/DensityM5S16N43.lean) |
| [5, 17](https://leapsinbounds.org/constants/book-ramsey-5-17/) | 40–47 | 43–45 | [Graph](lean/BookExtension/GraphExtend5S17N42.lean) | [Lean](lean/BookExtension/DensityM5S17N45.lean) |
| [5, 18](https://leapsinbounds.org/constants/book-ramsey-5-18/) | 41–49 | 43–47 | [Graph](lean/BookExtension/GraphExtend5S18N42.lean) | [Lean](lean/BookExtension/Finite.lean) |
| [5, 19](https://leapsinbounds.org/constants/book-ramsey-5-19/) | 44–51 | 45–49 | [Graph](lean/BookExtension/GraphOrbit5S19N44.lean) | [Lean](lean/BookExtension/Finite.lean) |
| [5, 20](https://leapsinbounds.org/constants/book-ramsey-5-20/) | 46–53 | 46–51 | — | [Lean](lean/BookExtension/Finite.lean) |
| [6, 12](https://leapsinbounds.org/constants/book-ramsey-6-12/) | 35–38 | 36–38 | [Graph](lean/BookExtension/GraphOrbit6S12N35.lean) | — |
| [6, 14](https://leapsinbounds.org/constants/book-ramsey-6-14/) | 37–42 | 39–42 | [Graph](lean/BookExtension/GraphExtend6S14N38.lean) | — |
| [6, 15](https://leapsinbounds.org/constants/book-ramsey-6-15/) | 38–44 | 40–44 | [Graph](lean/BookExtension/GraphVT39D16L1969.lean) | — |
| [6, 16](https://leapsinbounds.org/constants/book-ramsey-6-16/) | 40–46 | 42–46 | [Graph](lean/BookExtension/GraphOrbit6S16N41.lean) | — |
| [6, 17](https://leapsinbounds.org/constants/book-ramsey-6-17/) | 42–48 | 43–48 | [Graph](lean/BookExtension/GraphExtend6S17N42.lean) | — |
| [6, 18](https://leapsinbounds.org/constants/book-ramsey-6-18/) | 44–50 | 45–50 | [Graph](lean/BookExtension/GraphOrbit6S18N44.lean) | — |
| [6, 19](https://leapsinbounds.org/constants/book-ramsey-6-19/) | 45–53 | 47–51 | [Graph](lean/BookExtension/GraphOrbit6S19N46.lean) | [Lean](lean/BookExtension/DensityM6S19N51.lean) |
| [6, 20](https://leapsinbounds.org/constants/book-ramsey-6-20/) | 46–55 | 49–53 | [Graph](lean/BookExtension/GraphOrbit6S20N48.lean) | [Lean](lean/BookExtension/DensityM6S20N53.lean) |
| [7, 13](https://leapsinbounds.org/constants/book-ramsey-7-13/) | 39–42 | 41–42 | [Graph](lean/BookExtension/GraphOrbit7S13N40.lean) | — |
| [7, 14](https://leapsinbounds.org/constants/book-ramsey-7-14/) | 39–44 | 41–44 | [Graph](lean/BookExtension/GraphOrbit7S13N40.lean) | — |
| [7, 15](https://leapsinbounds.org/constants/book-ramsey-7-15/) | 42–46 | 43–46 | [Graph](lean/BookExtension/GraphOrbit7S15N42.lean) | — |
| [7, 16](https://leapsinbounds.org/constants/book-ramsey-7-16/) | 43–48 | 45–48 | [Graph](lean/BookExtension/GraphOrbit7S16N44.lean) | — |
| [7, 17](https://leapsinbounds.org/constants/book-ramsey-7-17/) | 45–50 | 46–50 | [Graph](lean/BookExtension/GraphOrbit7S17N45.lean) | — |
| [7, 18](https://leapsinbounds.org/constants/book-ramsey-7-18/) | 46–52 | 49–52 | [Graph](lean/BookExtension/GraphOrbit7S18N48.lean) | — |
| [7, 20](https://leapsinbounds.org/constants/book-ramsey-7-20/) | 49–57 | 52–56 | [Graph](lean/BookExtension/GraphCyclic7S20N51.lean) | [Lean](lean/BookExtension/Finite.lean) |
| [8, 13](https://leapsinbounds.org/constants/book-ramsey-8-13/) | 40–44 | 43–44 | [Graph](lean/BookExtension/GraphOrbit8S14N42.lean) | — |
| [8, 14](https://leapsinbounds.org/constants/book-ramsey-8-14/) | 40–46 | 43–46 | [Graph](lean/BookExtension/GraphOrbit8S14N42.lean) | — |
| [8, 15](https://leapsinbounds.org/constants/book-ramsey-8-15/) | 43–48 | 46–48 | [Graph](lean/BookExtension/GraphVT45D18L47089.lean) | — |
| [8, 16](https://leapsinbounds.org/constants/book-ramsey-8-16/) | 44–50 | 47–50 | [Graph](lean/BookExtension/GraphOrbit8S16N46.lean) | — |
| [8, 17](https://leapsinbounds.org/constants/book-ramsey-8-17/) | 46–52 | 49–52 | [Graph](lean/BookExtension/GraphOrbit8S17N48.lean) | — |
| [8, 19](https://leapsinbounds.org/constants/book-ramsey-8-19/) | 50–56 | 52–56 | [Graph](lean/BookExtension/GraphOrbit8S19N51.lean) | — |
| [8, 20](https://leapsinbounds.org/constants/book-ramsey-8-20/) | 50–58 | 53–58 | [Graph](lean/BookExtension/GraphOrbit8S20N52.lean) | — |
| [9, 12](https://leapsinbounds.org/constants/book-ramsey-9-12/) | 41–44 | **43** | [Graph](lean/BookExtension/GraphOrbit9S12N42.lean) | [Lean](lean/BookExtension/GapThreeInstances.lean) |
| [9, 13](https://leapsinbounds.org/constants/book-ramsey-9-13/) | 42–46 | **45** | [Graph](lean/BookExtension/GraphOrbit9S13N44.lean) | [Lean](lean/BookExtension/GapFour.lean) |
| [9, 14](https://leapsinbounds.org/constants/book-ramsey-9-14/) | 43–48 | 46–48 | [Graph](lean/BookExtension/GraphVT45D20L61369.lean) | — |
| [9, 15](https://leapsinbounds.org/constants/book-ramsey-9-15/) | 45–50 | 49–50 | [Graph](lean/BookExtension/GraphOrbit9S15N48.lean) | — |
| [9, 18](https://leapsinbounds.org/constants/book-ramsey-9-18/) | 51–56 | 52–56 | [Graph](lean/BookExtension/GraphOrbit9S18N51.lean) | — |
| [9, 20](https://leapsinbounds.org/constants/book-ramsey-9-20/) | 54–60 | 55–60 | [Graph](lean/BookExtension/GraphOrbit9S20N54.lean) | — |
| [10, 13](https://leapsinbounds.org/constants/book-ramsey-10-13/) | 45–48 | **47** | [Graph](lean/BookExtension/GraphOrbit10S13N46.lean) | [Lean](lean/BookExtension/GapThreeInstances.lean) |
| [10, 15](https://leapsinbounds.org/constants/book-ramsey-10-15/) | 47–52 | 51–52 | [Graph](lean/BookExtension/GraphOrbit10S15N50.lean) | — |
| [10, 16](https://leapsinbounds.org/constants/book-ramsey-10-16/) | 51–54 | 53–54 | [Graph](lean/BookExtension/GraphOrbit10S17N52.lean) | — |
| [10, 17](https://leapsinbounds.org/constants/book-ramsey-10-17/) | 51–56 | 53–56 | [Graph](lean/BookExtension/GraphOrbit10S17N52.lean) | — |
| [10, 18](https://leapsinbounds.org/constants/book-ramsey-10-18/) | 52–58 | 55–58 | [Graph](lean/BookExtension/GraphOrbit10S18N54.lean) | — |
| [10, 19](https://leapsinbounds.org/constants/book-ramsey-10-19/) | 53–60 | 56–60 | [Graph](lean/BookExtension/GraphOrbit10S19N55.lean) | — |
| [10, 20](https://leapsinbounds.org/constants/book-ramsey-10-20/) | 56–62 | 57–62 | [Graph](lean/BookExtension/GraphOrbit10S20N56.lean) | — |
