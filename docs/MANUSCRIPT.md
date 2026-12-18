# Manuscript index

Numbers and inclusive line ranges follow the supplied `qtkostka3.tex`, including Appendix A.
Page references use a local typesetting of this file without author blocks. For other layouts
use the result and equation numbers. The source manuscript is outside this repository.

The [worked example](SEMANTICS.md#the-hook-example) gives 25. The two exchanges
with a forced integer have different final pairs and hence different choices.

## Section maps

Each row points to one or more definitions and proofs. The 469 rows include proof steps,
conditions, unnumbered claims and example calculations. A row is a reading unit and can
use several declarations. The [reading conventions](SEMANTICS.md) explain parameter ranges,
index translations, normalizations and exceptional cases.

- [The two formulas](map/01.md) (47 rows)
- [Odd fillings and the refinement](map/02.md) (58 rows)
- [Evaluation and orthogonality](map/03.md) (39 rows)
- [Hecke actions, invariants and multiplicities](map/04.md) (93 rows)
- [The incidence table and the rank difference](map/05.md) (118 rows)
- [Cocharge, deletion and matching](map/06.md) (38 rows)
- [Appendix A. Interpolation and separation](map/A.md) (76 rows)

## Statements and proof claims

Theorems 1.10 and 6.3 have one proof. The 39 occurrences below have 38 distinct
guarded types. Open the type alias for the main statement and the detail links for component results.

| Result | Page | Lines | Theorem and exact type | Detail |
|---|---:|---|---|---|
| Theorem 1.1 | 2 | 173 to 185 | [`oddFormula`](../Papers/QtKostka/OddFormula.lean#L29) · [`OddFormula`](../Papers/QtKostka/OddFormula.lean#L23) | [01-08](map/01.md#item-01-08) |
| Corollary 1.2 | 2 | 193 to 196 | [`kostkaPositivity`](../Papers/QtKostka/OddFormula.lean#L44) · [`KostkaPositivity`](../Papers/QtKostka/OddFormula.lean#L39) | [01-10](map/01.md#item-01-10) |
| Theorem 1.10 | 4 | 508 to 530 | [`tableauBijection`](../Papers/QtKostka/TableauBijection.lean#L42) · [`TableauBijection`](../Papers/QtKostka/TableauBijection.lean#L30) | [01-38](map/01.md#item-01-38), [01-39](map/01.md#item-01-39) |
| Theorem 1.11 | 4 | 540 to 550 | [`tableauFormula`](../Papers/QtKostka/TableauFormula.lean#L32) · [`TableauFormula`](../Papers/QtKostka/TableauFormula.lean#L23) | [01-42](map/01.md#item-01-42) |
| Lemma 2.10 | 8 | 1053 to 1068 | [`standardizationLemma`](../Papers/QtKostka/Standardization.lean#L204) · [`StandardizationLemma`](../Papers/QtKostka/Standardization.lean#L194) | [02-45](map/02.md#item-02-45), [02-46](map/02.md#item-02-46) |
| Theorem 2.12 | 9 | 1147 to 1158 | [`refinedSchur`](../Papers/QtKostka/RefinedSchur.lean#L45) · [`RefinedSchur`](../Papers/QtKostka/RefinedSchur.lean#L36) | [02-54](map/02.md#item-02-54), [02-55](map/02.md#item-02-55) |
| Lemma 3.1 | 9 | 1212 to 1214 | [`colorFieldLemma`](../Papers/QtKostka/Main.lean#L133) · [`ColorFieldLemma`](../Papers/QtKostka/Main.lean#L125) | [03-03](map/03.md#item-03-03) |
| Lemma 3.3 | 10 | 1273 to 1290 | [`firstPositionsLemma`](../Papers/QtKostka/Main.lean#L150) · [`FirstPositionsLemma`](../Papers/QtKostka/Main.lean#L140) | [03-13](map/03.md#item-03-13), [03-14](map/03.md#item-03-14), [03-15](map/03.md#item-03-15) |
| Theorem 3.7 | 11 | 1383 to 1390 | [`fiberFirst`](../Papers/QtKostka/FirstDegree.lean#L38) · [`FiberFirst`](../Papers/QtKostka/FirstDegree.lean#L31) | [03-24](map/03.md#item-03-24) |
| Lemma 3.8 | 11 | 1397 to 1411 | [`orbitOrthogonality`](../Papers/QtKostka/Manuscript.lean#L51) · [`OrbitOrthogonality`](../Papers/QtKostka/Manuscript.lean#L48) | [03-26](map/03.md#item-03-26), [03-27](map/03.md#item-03-27) |
| Corollary 3.9 | 12 | 1440 to 1447 | [`fiberOrthogonality`](../Papers/QtKostka/FiberDuality.lean#L136) · [`FiberOrthogonality`](../Papers/QtKostka/FiberDuality.lean#L129) | [03-31](map/03.md#item-03-31) |
| Claim 3.9.1 | 12 | 1489 to 1496 | [`switchClaim`](../Papers/QtKostka/FiberSwitch.lean#L112) · [`SwitchClaim`](../Papers/QtKostka/FiberSwitch.lean#L104) | [03-34](map/03.md#item-03-34) |
| Proposition 4.3 | 14 | 1639 to 1702 | [`heckeActions`](../Papers/QtKostka/HeckeActions.lean#L89) · [`HeckeActions`](../Papers/QtKostka/HeckeActions.lean#L75) | [04-07](map/04.md#item-04-07), [04-08](map/04.md#item-04-08), [04-09](map/04.md#item-04-09), [04-10](map/04.md#item-04-10), [04-11](map/04.md#item-04-11), [04-12](map/04.md#item-04-12), [04-13](map/04.md#item-04-13), [04-14](map/04.md#item-04-14), [04-15](map/04.md#item-04-15) |
| Lemma 4.5 | 16 | 1930 to 1936 | [`liftInvariants`](../Papers/QtKostka/InvariantExact.lean#L99) · [`LiftInvariants`](../Papers/QtKostka/InvariantExact.lean#L89) | [04-35](map/04.md#item-04-35) |
| Lemma 4.6 | 16 | 1943 to 1948 | [`refinementValues`](../Papers/QtKostka/RefinementValues.lean#L71) · [`RefinementValues`](../Papers/QtKostka/RefinementValues.lean#L62) | [04-37](map/04.md#item-04-37) |
| Lemma 4.7 | 16 | 2000 to 2031 | [`firstRefinement`](../Papers/QtKostka/FirstInvariant.lean#L47) · [`FirstRefinementLemma`](../Papers/QtKostka/FirstInvariant.lean#L37) | [04-43](map/04.md#item-04-43), [04-44](map/04.md#item-04-44), [04-45](map/04.md#item-04-45), [04-46](map/04.md#item-04-46) |
| Theorem 4.8 | 17 | 2117 to 2145 | [`blockBasis`](../Papers/QtKostka/BlockBasis.lean#L52) · [`BlockBasis`](../Papers/QtKostka/BlockBasis.lean#L41) | [04-54](map/04.md#item-04-54), [04-55](map/04.md#item-04-55), [04-56](map/04.md#item-04-56), [04-57](map/04.md#item-04-57) |
| Corollary 4.9 | 19 | 2312 to 2318 | [`degreeDistribution`](../Papers/QtKostka/DegreeDistribution.lean#L78) · [`DegreeDistribution`](../Papers/QtKostka/DegreeDistribution.lean#L67) | [04-72](map/04.md#item-04-72) |
| Lemma 4.11 | 20 | 2381 to 2404 | [`frobeniusInvariants`](../Papers/QtKostka/Frobenius.lean#L74) · [`FrobeniusInvariants`](../Papers/QtKostka/Frobenius.lean#L62) | [04-81](map/04.md#item-04-81), [04-82](map/04.md#item-04-82), [04-83](map/04.md#item-04-83), [04-84](map/04.md#item-04-84) |
| Theorem 4.12 | 20 | 2439 to 2446 | [`stableRefinedFrobenius`](../Papers/QtKostka/RefinedStable.lean#L93) · [`StableRefinedFrobenius`](../Papers/QtKostka/RefinedStable.lean#L86) | [04-90](map/04.md#item-04-90) |
| Lemma 5.1 | 21 | 2547 to 2558 | [`increasingBlocks`](../Papers/QtKostka/IncreasingBlocks.lean#L37) · [`IncreasingBlocks`](../Papers/QtKostka/IncreasingBlocks.lean#L28) | [05-10](map/05.md#item-05-10), [05-11](map/05.md#item-05-11) |
| Lemma 5.2 | 22 | 2631 to 2636 | [`twoKostka`](../Papers/QtKostka/SpechtSign.lean#L68) · [`TwoKostka`](../Papers/QtKostka/SpechtSign.lean#L62) | [05-20](map/05.md#item-05-20) |
| Theorem 5.4 | 22 | 2690 to 2706 | [`sortingRanks`](../Papers/QtKostka/Manuscript.lean#L94) · [`SortingRanks`](../Papers/QtKostka/Manuscript.lean#L85) | [05-26](map/05.md#item-05-26), [05-27](map/05.md#item-05-27), [05-28](map/05.md#item-05-28) |
| Claim 5.4.1 | 23 | 2740 to 2743 | [`sortingClaim`](../Papers/QtKostka/Manuscript.lean#L79) · [`SortingClaim`](../Papers/QtKostka/Manuscript.lean#L72) | [05-33](map/05.md#item-05-33) |
| Lemma 5.6 | 24 | 2887 to 2903 | [`lowerAnnihilator`](../Papers/QtKostka/Annihilator.lean#L74) · [`LowerAnnihilator`](../Papers/QtKostka/Annihilator.lean#L66) | [05-48](map/05.md#item-05-48), [05-49](map/05.md#item-05-49) |
| Theorem 5.7 | 25 | 2970 to 2984 | [`rankDifference`](../Papers/QtKostka/RankDifference.lean#L62) · [`RankDifference`](../Papers/QtKostka/RankDifference.lean#L48) | [05-54](map/05.md#item-05-54), [05-55](map/05.md#item-05-55) |
| Lemma 5.9 | 26 | 3179 to 3187 | [`incidenceParity`](../Papers/QtKostka/IncidenceParity.lean#L52) · [`IncidenceParity`](../Papers/QtKostka/IncidenceParity.lean#L37) | [05-70](map/05.md#item-05-70) |
| Lemma 5.10 | 27 | 3247 to 3273 | [`higherFlagLemma`](../Papers/QtKostka/HigherFlags.lean#L28) · [`HigherFlagLemma`](../Papers/QtKostka/HigherFlags.lean#L17) | [05-76](map/05.md#item-05-76), [05-77](map/05.md#item-05-77), [05-78](map/05.md#item-05-78) |
| Lemma 5.11 | 29 | 3407 to 3427 | [`outputValueLemma`](../Papers/QtKostka/OutputValues.lean#L36) · [`OutputValueLemma`](../Papers/QtKostka/OutputValues.lean#L28) | [05-92](map/05.md#item-05-92), [05-93](map/05.md#item-05-93), [05-94](map/05.md#item-05-94) |
| Lemma 6.1 | 32 | 3732 to 3739 | [`cochargeOdd`](../Papers/QtKostka/CochargeOdd.lean#L53) · [`CochargeOdd`](../Papers/QtKostka/CochargeOdd.lean#L48) | [06-02](map/06.md#item-06-02) |
| Proposition 6.2 | 32 | 3809 to 3838 | [`tableauLists`](../Papers/QtKostka/TableauLists.lean#L68) · [`TableauLists`](../Papers/QtKostka/TableauLists.lean#L61) | [06-11](map/06.md#item-06-11), [06-12](map/06.md#item-06-12), [06-13](map/06.md#item-06-13), [06-14](map/06.md#item-06-14), [06-15](map/06.md#item-06-15) |
| Theorem 6.3 | 34 | 3943 to 3961 | [`tableauBijection`](../Papers/QtKostka/TableauBijection.lean#L42) · [`TableauBijection`](../Papers/QtKostka/TableauBijection.lean#L30) | [06-24](map/06.md#item-06-24), [06-25](map/06.md#item-06-25) |
| Proposition A.1 | 35 | 4094 to 4103 | [`separating`](../Papers/QtKostka/Separating.lean#L28) · [`Separating`](../Papers/QtKostka/Separating.lean#L21) | [A-02](map/A.md#item-a-02) |
| Lemma A.3 | 36 | 4287 to 4299 | [`appendLemma`](../Papers/QtKostka/AppendForms.lean#L144) · [`AppendLemma`](../Papers/QtKostka/AppendForms.lean#L135) | [A-17](map/A.md#item-a-17) |
| Lemma A.4 | 37 | 4362 to 4384 | [`firstBasis`](../Papers/QtKostka/WordBasis.lean#L60) · [`FirstBasis`](../Papers/QtKostka/WordBasis.lean#L50) | [A-24](map/A.md#item-a-24) |
| Lemma A.5 | 38 | 4460 to 4471 | [`interchange`](../Papers/QtKostka/Interchange.lean#L119) · [`Interchange`](../Papers/QtKostka/Interchange.lean#L108) | [A-32](map/A.md#item-a-32) |
| Lemma A.6 | 39 | 4513 to 4523 | [`wordInterpolation`](../Papers/QtKostka/WordInterpolation.lean#L78) · [`WordInterpolation`](../Papers/QtKostka/WordInterpolation.lean#L72) | [A-37](map/A.md#item-a-37) |
| Lemma A.9 | 40 | 4639 to 4642 | [`wordDegreeLemma`](../Papers/QtKostka/WordDegree.lean#L64) · [`WordDegreeLemma`](../Papers/QtKostka/WordDegree.lean#L57) | [A-49](map/A.md#item-a-49) |
| Lemma A.10 | 41 | 4746 to 4765 | [`earlierConstruction`](../Papers/QtKostka/Manuscript.lean#L116) · [`EarlierConstruction`](../Papers/QtKostka/Manuscript.lean#L102) | [A-60](map/A.md#item-a-60), [A-61](map/A.md#item-a-61), [A-62](map/A.md#item-a-62) |

## Enumerated items

The links follow each numbered list within a result. In Lemma A.4 the three items
define the comparison used in the statement.

| Result | Item | Lines | Detail |
|---|---:|---:|---|
| Theorem 1.10 | 1 | 512 to 524 | [01-38](map/01.md#item-01-38) |
| Theorem 1.10 | 2 | 525 to 530 | [01-39](map/01.md#item-01-39) |
| Lemma 2.10 | 1 | 1056 to 1060 | [02-45](map/02.md#item-02-45) |
| Lemma 2.10 | 2 | 1061 to 1068 | [02-46](map/02.md#item-02-46) |
| Lemma 3.3 | 1 | 1276 to 1279 | [03-13](map/03.md#item-03-13) |
| Lemma 3.3 | 2 | 1280 to 1284 | [03-14](map/03.md#item-03-14) |
| Lemma 3.3 | 3 | 1285 to 1290 | [03-15](map/03.md#item-03-15) |
| Lemma 3.8 | 1 | 1400 to 1405 | [03-26](map/03.md#item-03-26) |
| Lemma 3.8 | 2 | 1406 to 1411 | [03-27](map/03.md#item-03-27) |
| Proposition 4.3 | 1 | 1642 to 1648 | [04-07](map/04.md#item-04-07) |
| Proposition 4.3 | 2 | 1649 to 1667 | [04-08](map/04.md#item-04-08), [04-09](map/04.md#item-04-09), [04-10](map/04.md#item-04-10) |
| Proposition 4.3 | 3 | 1668 to 1670 | [04-11](map/04.md#item-04-11) |
| Proposition 4.3 | 4 | 1671 to 1678 | [04-12](map/04.md#item-04-12) |
| Proposition 4.3 | 5 | 1679 to 1689 | [04-13](map/04.md#item-04-13) |
| Proposition 4.3 | 6 | 1690 to 1695 | [04-14](map/04.md#item-04-14) |
| Proposition 4.3 | 7 | 1696 to 1702 | [04-15](map/04.md#item-04-15) |
| Lemma 4.7 | 1 | 2003 to 2006 | [04-43](map/04.md#item-04-43) |
| Lemma 4.7 | 2 | 2007 to 2015 | [04-44](map/04.md#item-04-44) |
| Lemma 4.7 | 3 | 2016 to 2022 | [04-45](map/04.md#item-04-45) |
| Lemma 4.7 | 4 | 2023 to 2031 | [04-46](map/04.md#item-04-46) |
| Theorem 4.8 | 1 | 2120 to 2125 | [04-54](map/04.md#item-04-54) |
| Theorem 4.8 | 2 | 2126 to 2131 | [04-55](map/04.md#item-04-55) |
| Theorem 4.8 | 3 | 2132 to 2139 | [04-56](map/04.md#item-04-56) |
| Theorem 4.8 | 4 | 2140 to 2145 | [04-57](map/04.md#item-04-57) |
| Lemma 4.11 | 1 | 2384 to 2389 | [04-81](map/04.md#item-04-81) |
| Lemma 4.11 | 2 | 2390 to 2394 | [04-82](map/04.md#item-04-82) |
| Lemma 4.11 | 3 | 2395 to 2398 | [04-83](map/04.md#item-04-83) |
| Lemma 4.11 | 4 | 2399 to 2404 | [04-84](map/04.md#item-04-84) |
| Lemma 5.1 | 1 | 2550 to 2554 | [05-10](map/05.md#item-05-10) |
| Lemma 5.1 | 2 | 2555 to 2558 | [05-11](map/05.md#item-05-11) |
| Theorem 5.4 | 1 | 2693 to 2696 | [05-26](map/05.md#item-05-26) |
| Theorem 5.4 | 2 | 2697 to 2700 | [05-27](map/05.md#item-05-27) |
| Theorem 5.4 | 3 | 2701 to 2706 | [05-28](map/05.md#item-05-28) |
| Lemma 5.6 | 1 | 2890 to 2896 | [05-48](map/05.md#item-05-48) |
| Lemma 5.6 | 2 | 2897 to 2903 | [05-49](map/05.md#item-05-49) |
| Theorem 5.7 | 1 | 2973 to 2976 | [05-54](map/05.md#item-05-54) |
| Theorem 5.7 | 2 | 2977 to 2984 | [05-55](map/05.md#item-05-55) |
| Lemma 5.10 | 1 | 3250 to 3255 | [05-76](map/05.md#item-05-76) |
| Lemma 5.10 | 2 | 3256 to 3265 | [05-77](map/05.md#item-05-77) |
| Lemma 5.10 | 3 | 3266 to 3273 | [05-78](map/05.md#item-05-78) |
| Lemma 5.11 | 1 | 3410 to 3415 | [05-92](map/05.md#item-05-92) |
| Lemma 5.11 | 2 | 3416 to 3419 | [05-93](map/05.md#item-05-93) |
| Lemma 5.11 | 3 | 3420 to 3427 | [05-94](map/05.md#item-05-94) |
| Proposition 6.2 | 1 | 3812 to 3817 | [06-12](map/06.md#item-06-12) |
| Proposition 6.2 | 2 | 3818 to 3824 | [06-13](map/06.md#item-06-13) |
| Proposition 6.2 | 3 | 3825 to 3829 | [06-14](map/06.md#item-06-14) |
| Proposition 6.2 | 4 | 3830 to 3838 | [06-15](map/06.md#item-06-15) |
| Theorem 6.3 | 1 | 3947 to 3951 | [06-24](map/06.md#item-06-24) |
| Theorem 6.3 | 2 | 3952 to 3961 | [06-25](map/06.md#item-06-25) |
| Lemma A.4 | 1 | 4374 to 4374 | [A-24](map/A.md#item-a-24) |
| Lemma A.4 | 2 | 4375 to 4376 | [A-24](map/A.md#item-a-24) |
| Lemma A.4 | 3 | 4377 to 4384 | [A-24](map/A.md#item-a-24) |
| Lemma A.10 | 1 | 4752 to 4752 | [A-61](map/A.md#item-a-61) |
| Lemma A.10 | 2 | 4753 to 4765 | [A-62](map/A.md#item-a-62) |

## Definitions and examples

| Item | Page | Lines | Detail |
|---|---:|---|---|
| Definition 1.3 | 2 | 250 to 270 | [01-17](map/01.md#item-01-17), [01-18](map/01.md#item-01-18) |
| Definition 1.4 | 2 | 272 to 288 | [01-19](map/01.md#item-01-19) |
| Definition 1.5 | 3 | 290 to 303 | [01-20](map/01.md#item-01-20) |
| Definition 1.6 | 3 | 360 to 379 | [01-27](map/01.md#item-01-27) |
| Example 1.7 | 3 | 381 to 438 | [01-28](map/01.md#item-01-28), [01-29](map/01.md#item-01-29), [01-30](map/01.md#item-01-30), [01-31](map/01.md#item-01-31), [01-32](map/01.md#item-01-32) |
| Definition 1.8 | 4 | 440 to 457 | [01-33](map/01.md#item-01-33), [01-34](map/01.md#item-01-34) |
| Example 1.9 | 4 | 464 to 503 | [01-36](map/01.md#item-01-36), [01-37](map/01.md#item-01-37) |
| Definition 2.1 | 5 | 599 to 610 | [02-03](map/02.md#item-02-03), [02-04](map/02.md#item-02-04) |
| Example 2.2 | 5 | 612 to 645 | [02-05](map/02.md#item-02-05) |
| Definition 2.3 | 5 | 647 to 666 | [02-06](map/02.md#item-02-06), [02-07](map/02.md#item-02-07), [02-08](map/02.md#item-02-08) |
| Definition 2.4 | 5 | 679 to 688 | [02-10](map/02.md#item-02-10) |
| Example 2.5 | 5 | 690 to 697 | [02-11](map/02.md#item-02-11) |
| Definition 2.6 | 6 | 699 to 708 | [02-12](map/02.md#item-02-12) |
| Example 2.7 | 6 | 718 to 747 | [02-14](map/02.md#item-02-14) |
| Example 2.8 | 6 | 822 to 910 | [02-24](map/02.md#item-02-24), [02-25](map/02.md#item-02-25), [02-26](map/02.md#item-02-26), [02-27](map/02.md#item-02-27), [02-28](map/02.md#item-02-28), [02-29](map/02.md#item-02-29), [02-30](map/02.md#item-02-30), [02-31](map/02.md#item-02-31) |
| Definition 2.9 | 7 | 912 to 926 | [02-32](map/02.md#item-02-32) |
| Definition 2.11 | 9 | 1113 to 1125 | [02-51](map/02.md#item-02-51) |
| Definition 3.2 | 10 | 1260 to 1271 | [03-12](map/03.md#item-03-12) |
| Definition 3.4 | 11 | 1347 to 1359 | [03-21](map/03.md#item-03-21) |
| Definition 3.5 | 11 | 1361 to 1366 | [03-22](map/03.md#item-03-22) |
| Definition 3.6 | 11 | 1368 to 1381 | [03-23](map/03.md#item-03-23) |
| Definition 4.1 | 13 | 1600 to 1606 | [04-03](map/04.md#item-04-03) |
| Definition 4.2 | 13 | 1627 to 1637 | [04-06](map/04.md#item-04-06) |
| Definition 4.4 | 16 | 1913 to 1920 | [04-32](map/04.md#item-04-32) |
| Definition 4.10 | 19 | 2357 to 2364 | [04-78](map/04.md#item-04-78) |
| Definition 5.3 | 22 | 2674 to 2688 | [05-25](map/05.md#item-05-25) |
| Definition 5.5 | 24 | 2860 to 2877 | [05-45](map/05.md#item-05-45), [05-46](map/05.md#item-05-46) |
| Definition 5.8 | 26 | 3171 to 3177 | [05-69](map/05.md#item-05-69) |
| Definition A.2 | 36 | 4202 to 4227 | [A-09](map/A.md#item-a-09), [A-10](map/A.md#item-a-10) |
| Definition A.7 | 39 | 4589 to 4607 | [A-44](map/A.md#item-a-44) |
| Example A.8 | 40 | 4630 to 4637 | [A-47](map/A.md#item-a-47), [A-48](map/A.md#item-a-48) |
| Example A.11 | 42 | 4887 to 4913 | [A-73](map/A.md#item-a-73), [A-74](map/A.md#item-a-74), [A-75](map/A.md#item-a-75), [A-76](map/A.md#item-a-76) |

## Numbered equations

| Equation | Page | Label line | Detail |
|---|---:|---:|---|
| (1) | 1 | 90 | [01-02](map/01.md#item-01-02) |
| (2) | 1 | 157 | [01-06](map/01.md#item-01-06) |
| (3) | 2 | 175 | [01-08](map/01.md#item-01-08) |
| (4) | 2 | 259 | [01-18](map/01.md#item-01-18) |
| (5) | 2 | 264 | [01-18](map/01.md#item-01-18) |
| (6) | 2 | 283 | [01-19](map/01.md#item-01-19) |
| (7) | 3 | 292 | [01-20](map/01.md#item-01-20) |
| (8) | 3 | 296 | [01-20](map/01.md#item-01-20) |
| (9) | 3 | 309 | [01-22](map/01.md#item-01-22) |
| (10) | 3 | 323 | [01-23](map/01.md#item-01-23) |
| (11) | 3 | 349 | [01-25](map/01.md#item-01-25) |
| (12) | 4 | 513 | [01-38](map/01.md#item-01-38) |
| (13) | 4 | 521 | [01-38](map/01.md#item-01-38) |
| (14) | 4 | 542 | [01-42](map/01.md#item-01-42) |
| (15) | 5 | 674 | [02-09](map/02.md#item-02-09) |
| (16) | 6 | 757 | [02-16](map/02.md#item-02-16) |
| (17) | 8 | 1057 | [02-45](map/02.md#item-02-45) |
| (18) | 8 | 1062 | [02-46](map/02.md#item-02-46) |
| (19) | 9 | 1138 | [02-53](map/02.md#item-02-53) |
| (20) | 9 | 1152 | [02-55](map/02.md#item-02-55) |
| (21) | 10 | 1268 | [03-12](map/03.md#item-03-12) |
| (22) | 10 | 1277 | [03-13](map/03.md#item-03-13) |
| (23) | 10 | 1281 | [03-14](map/03.md#item-03-14) |
| (24) | 10 | 1286 | [03-15](map/03.md#item-03-15) |
| (25) | 11 | 1351 | [03-21](map/03.md#item-03-21) |
| (26) | 11 | 1386 | [03-24](map/03.md#item-03-24) |
| (27) | 11 | 1403 | [03-26](map/03.md#item-03-26) |
| (28) | 11 | 1407 | [03-27](map/03.md#item-03-27) |
| (29) | 12 | 1444 | [03-31](map/03.md#item-03-31) |
| (30) | 12 | 1485 | [03-33](map/03.md#item-03-33) |
| (31) | 12 | 1491 | [03-34](map/03.md#item-03-34) |
| (32) | 13 | 1540 | [03-37](map/03.md#item-03-37) |
| (33) | 13 | 1632 | [04-06](map/04.md#item-04-06) |
| (34) | 13 | 1633 | [04-06](map/04.md#item-04-06) |
| (35) | 14 | 1643 | [04-07](map/04.md#item-04-07) |
| (36) | 14 | 1651 | [04-08](map/04.md#item-04-08) |
| (37) | 14 | 1658 | [04-09](map/04.md#item-04-09) |
| (38) | 14 | 1663 | [04-10](map/04.md#item-04-10) |
| (39) | 14 | 1672 | [04-12](map/04.md#item-04-12) |
| (40) | 14 | 1681 | [04-13](map/04.md#item-04-13) |
| (41) | 14 | 1692 | [04-14](map/04.md#item-04-14) |
| (42) | 14 | 1698 | [04-15](map/04.md#item-04-15) |
| (43) | 16 | 2004 | [04-43](map/04.md#item-04-43) |
| (44) | 17 | 2009 | [04-44](map/04.md#item-04-44) |
| (45) | 17 | 2017 | [04-45](map/04.md#item-04-45) |
| (46) | 17 | 2025 | [04-46](map/04.md#item-04-46) |
| (47) | 17 | 2111 | [04-53](map/04.md#item-04-53) |
| (48) | 17 | 2121 | [04-54](map/04.md#item-04-54) |
| (49) | 17 | 2127 | [04-55](map/04.md#item-04-55) |
| (50) | 18 | 2136 | [04-56](map/04.md#item-04-56) |
| (51) | 18 | 2138 | [04-56](map/04.md#item-04-56) |
| (52) | 18 | 2141 | [04-57](map/04.md#item-04-57) |
| (53) | 18 | 2194 | [04-63](map/04.md#item-04-63) |
| (54) | 19 | 2314 | [04-72](map/04.md#item-04-72) |
| (55) | 19 | 2341 | [04-75](map/04.md#item-04-75) |
| (56) | 19 | 2361 | [04-78](map/04.md#item-04-78) |
| (57) | 20 | 2368 | [04-79](map/04.md#item-04-79) |
| (58) | 20 | 2385 | [04-81](map/04.md#item-04-81) |
| (59) | 20 | 2391 | [04-82](map/04.md#item-04-82) |
| (60) | 20 | 2396 | [04-83](map/04.md#item-04-83) |
| (61) | 20 | 2400 | [04-84](map/04.md#item-04-84) |
| (62) | 20 | 2442 | [04-90](map/04.md#item-04-90) |
| (63) | 21 | 2527 | [05-07](map/05.md#item-05-07) |
| (64) | 21 | 2551 | [05-10](map/05.md#item-05-10) |
| (65) | 22 | 2633 | [05-20](map/05.md#item-05-20) |
| (66) | 22 | 2668 | [05-24](map/05.md#item-05-24) |
| (67) | 22 | 2683 | [05-25](map/05.md#item-05-25) |
| (68) | 22 | 2694 | [05-26](map/05.md#item-05-26) |
| (69) | 22 | 2698 | [05-27](map/05.md#item-05-27) |
| (70) | 22 | 2702 | [05-28](map/05.md#item-05-28) |
| (71) | 23 | 2728 | [05-31](map/05.md#item-05-31) |
| (72) | 24 | 2854 | [05-44](map/05.md#item-05-44) |
| (73) | 24 | 2863 | [05-45](map/05.md#item-05-45) |
| (74) | 24 | 2873 | [05-46](map/05.md#item-05-46) |
| (75) | 24 | 2893 | [05-48](map/05.md#item-05-48) |
| (76) | 24 | 2898 | [05-49](map/05.md#item-05-49) |
| (77) | 25 | 2974 | [05-54](map/05.md#item-05-54) |
| (78) | 25 | 2978 | [05-55](map/05.md#item-05-55) |
| (79) | 26 | 3166 | [05-68](map/05.md#item-05-68) |
| (80) | 26 | 3174 | [05-69](map/05.md#item-05-69) |
| (81) | 26 | 3181 | [05-70](map/05.md#item-05-70) |
| (82) | 27 | 3232 | [05-74](map/05.md#item-05-74) |
| (83) | 27 | 3238 | [05-75](map/05.md#item-05-75) |
| (84) | 27 | 3251 | [05-76](map/05.md#item-05-76) |
| (85) | 27 | 3258 | [05-77](map/05.md#item-05-77) |
| (86) | 27 | 3267 | [05-78](map/05.md#item-05-78) |
| (87) | 29 | 3411 | [05-92](map/05.md#item-05-92) |
| (88) | 29 | 3417 | [05-93](map/05.md#item-05-93) |
| (89) | 29 | 3421 | [05-94](map/05.md#item-05-94) |
| (90) | 29 | 3458 | [05-97](map/05.md#item-05-97) |
| (91) | 30 | 3620 | [05-111](map/05.md#item-05-111) |
| (92) | 32 | 3734 | [06-02](map/06.md#item-06-02) |
| (93) | 32 | 3743 | [06-03](map/06.md#item-06-03) |
| (94) | 32 | 3791 | [06-10](map/06.md#item-06-10) |
| (95) | 32 | 3813 | [06-12](map/06.md#item-06-12) |
| (96) | 33 | 3820 | [06-13](map/06.md#item-06-13) |
| (97) | 33 | 3826 | [06-14](map/06.md#item-06-14) |
| (98) | 33 | 3831 | [06-15](map/06.md#item-06-15) |
| (99) | 33 | 3860 | [06-17](map/06.md#item-06-17) |
| (100) | 34 | 3954 | [06-25](map/06.md#item-06-25) |
| (A.1) | 35 | 4111 | [A-03](map/A.md#item-a-03) |
| (A.2) | 35 | 4160 | [A-06](map/A.md#item-a-06) |
| (A.3) | 36 | 4245 | [A-13](map/A.md#item-a-13) |
| (A.4) | 36 | 4260 | [A-14](map/A.md#item-a-14) |
| (A.5) | 39 | 4582 | [A-43](map/A.md#item-a-43) |
| (A.6) | 39 | 4614 | [A-45](map/A.md#item-a-45) |
| (A.7) | 39 | 4626 | [A-46](map/A.md#item-a-46) |
| (A.8) | 41 | 4755 | [A-62](map/A.md#item-a-62) |

## Literature and mathematical inputs

Historical attributions and references to alternate methods are distinguished from
assertions used in the argument. The source does not define all the constructions
mentioned in its survey. No historical attribution is a premise in Lean.

| Lines | Role | Scope |
|---|---|---|
| 81 to 104 | context and input | The normalization and Schur coordinates fix the convention. The natural polynomial lift proves both integrality and positivity independently of the cited proofs. |
| 105 to 120 | background | The discussion of bigraded modules, geometric proofs, wreath products and the Catalan-function version of the k-Schur refinement surveys earlier results. These results are not hypotheses of the argument. |
| 122 to 145 | background | The literature survey includes hook cases, semistandard cocharge at q zero, rigged configurations and bounded shapes. The present two formulas apply to all these shape classes without identifying them with each earlier formula. |
| 156 to 165 | input | The HHL identity is proved for the independently characterized basis. Its historical attribution is separate. |
| 187 to 188 | background | Comparison with a parity rule for Schubert polynomials. No result on Schubert structure constants is invoked. |
| 189 to 204 | context and input | Attributions and proof strategy. Positivity itself is proved using fillings, including the semisimple algebra needed in the proof. |
| 205 to 207 | background | The comparison with Hilbert schemes, Kazhdan-Lusztig theory and LLT positivity describes other proofs. These theories supply no premises here. |
| 209 to 222 | input | Evaluation at one and the standard cocharge formula for a row are proved, independently of their citations. |
| 346 to 354 | convention | The standard-tableau cocharge convention is fixed explicitly. |
| 586 to 589 | background | A comparison of parity conditions introducing the incidence table. The column restriction and parity test are both defined here. |
| 1127 to 1135 | input | The inversion and major-index identities are proved with nonnegative inversion exponent. |
| 1612 to 1614 | convention | The anti-involution fixing the generators translates right Specht modules to the left convention used here. |
| 1750 to 1768 | input | The polynomial Hecke relations over the integral polynomial ring and their specialization to the chosen finite field are checked directly. |
| 1926 to 1928 | input | Split semisimplicity and the indexing of simple modules are proved over the chosen field. |
| 2339 to 2343 | input | The one-block generating function identity is proved, including the empty cases. |
| 2366 to 2370 | input | The Schur monomial coefficient is identified with the ordinary tableau count. |
| 2412 to 2415 | input | The permutation module has a Specht filtration with the indicated multiplicities and the resulting decomposition is proved. |
| 2526 to 2534 | input | All three generator formulas on the induced row basis are established. |
| 2657 to 2664 | input | The elementary product has the conjugate Kostka numbers as its Schur coefficients. |
| 2666 to 2672 | input | The diagonal and dominance statements for ordinary Kostka numbers are proved. |
| 3741 to 3747 | input | The cited principal specialization of the Schur function is proved by tableau standardization and an independent step expansion. |
| 3759 to 3775 | input | The Cauchy coefficient identity is proved with explicit finite stabilization. |
| 4068 to 4070 | input | Both nonnegativities are derived from actual filling statistics. |
| 4915 to 4917 | disclosure | The authors describe a collaboration with ChatGPT beginning in July 2026 and retain full responsibility for the work. |

## Reproduction

The [machine-readable map](../Verification/Manuscript.json) also pins the SHA-256 digest of the TeX file.
The [declaration manifest](../Verification/Declarations.json) gives full names, source lines
and file hashes. [Verification](VERIFICATION.md) regenerates every type, direct dependency
and transitive axiom record.
