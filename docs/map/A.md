# Appendix A. Interpolation and separation

[Index](../MANUSCRIPT.md) · [Conventions](../SEMANTICS.md) · [Proof guide](../PROOF.md)

Identifiers without a namespace prefix are in `LeanSF.QtKostka`. Each name links to the
declaration. Consequences can require all the listed results together.

## Item A-01

Lines 4076 to 4089 · CONSEQUENCE

Descent separation follows from the global interpolation theorem. Word interpolation is specialized to the filling set.

[`separating`](../../Papers/QtKostka/Separating.lean#L28) · [`wordInterpolation`](../../Papers/QtKostka/WordInterpolation.lean#L78) · [`fillingWord_specialization`](../../Papers/QtKostka/SegmentValue.lean#L75)

## Item A-02

Lines 4094 to 4103 · RESULT · Proposition A.1

Proposition A.1, for each filling a polynomial of degree at most its degree is nonzero there and vanishes at all earlier fillings.

[`Separating`](../../Papers/QtKostka/Separating.lean#L21) · [`separating`](../../Papers/QtKostka/Separating.lean#L28)

## Item A-03

Lines 4105 to 4124 · PROOF · (A.1)

Equation (A.1), for every integer threshold from minus one through the number of unordered pairs, all low-degree positions are first positions. Their count is bounded above by the filtered dimension.

[`lowFillings_subset`](../../Papers/QtKostka/GlobalFirst.lean#L32) · [`card_globalFirst`](../../Papers/QtKostka/GlobalFirst.lean#L68)

## Item A-04

Lines 4126 to 4133 · PROOF

Reversing values exchanges complementary inequalities for each comparison, so the two degrees sum to the total number of comparisons.

[`lt_comparisonIndex`](../../Papers/QtKostka/Attack.lean#L162) · [`degreePairs_complement`](../../Papers/QtKostka/Complement.lean#L75) · [`fillingDegree_complement`](../../Papers/QtKostka/Complement.lean#L86) · [`complement_degree`](../../Papers/QtKostka/Complement.lean#L93)

## Item A-05

Lines 4134 to 4148 · PROOF

The reversal is involutive. The two low-degree counts and the two first-position counts each sum to the dimension of the full function space.

[`complement_mem_lowFillings`](../../Papers/QtKostka/GlobalFirst.lean#L45) · [`complementWord_twice`](../../Papers/QtKostka/Complement.lean#L32) · [`card_lowFillings_add`](../../Papers/QtKostka/GlobalFirst.lean#L52) · [`card_globalFirst_add`](../../Papers/QtKostka/GlobalFirst.lean#L76) · [`finrank_fillingSpace`](../../Papers/QtKostka/GlobalFirst.lean#L96)

## Item A-06

Lines 4149 to 4163 · PROOF · (A.2)

Equation (A.2), orthogonality and nondegeneracy bound the sum of the two dimensions. The matching lower bound forces each inclusion in (A.1) to be an equality.

[`globalOrthogonality`](../../Papers/QtKostka/Coordinates.lean#L113) · [`fillingSpace_dual`](../../Papers/QtKostka/OrbitDuality.lean#L139) · [`LeanSF.FunctionSpace.pairing_nondegenerate`](../../SymmetricFunctions/FirstPositions.lean#L38) · [`LeanSF.FunctionSpace.finrank_orthogonal`](../../SymmetricFunctions/FirstPositions.lean#L59) · [`card_globalFirst_add`](../../Papers/QtKostka/GlobalFirst.lean#L76) · [`card_lowFillings_add`](../../Papers/QtKostka/GlobalFirst.lean#L52) · [`globalFirst_eq`](../../Papers/QtKostka/GlobalFirst.lean#L86)

## Item A-07

Lines 4165 to 4171 · PROOF

A global witness with first position in the specified descent fiber vanishes on all earlier fibers and restricts to a witness with the same first position.

[`filling_descent_mono`](../../Papers/QtKostka/DescentInterval.lean#L22) · [`fiber_interval`](../../Papers/QtKostka/DescentInterval.lean#L31) · [`before_fiber_iff`](../../Papers/QtKostka/DescentInterval.lean#L48) · [`isFirst_fiber_iff`](../../Papers/QtKostka/DescentInterval.lean#L57) · [`mem_firstSpace`](../../Papers/QtKostka/Restriction.lean#L59) · [`firstOnFiber_iff`](../../Papers/QtKostka/FiberDuality.lean#L52)

## Item A-08

Lines 4173 to 4191 · PROOF

Extending a relative witness gives zero on earlier fibers and on all earlier points of the same fiber. Intersecting (A.2) with that fiber gives precisely the prescribed degree cutoff.

[`mem_firstSpace`](../../Papers/QtKostka/Restriction.lean#L59) · [`firstOnFiber_iff`](../../Papers/QtKostka/FiberDuality.lean#L52) · [`globalFirst_eq`](../../Papers/QtKostka/GlobalFirst.lean#L86) · [`firstOnFiber_eq`](../../Papers/QtKostka/FirstDegree.lean#L23)

## Item A-09

Lines 4196 to 4216 · DEFINITION · Definition A.2

Definition A.2. Use a positive width and arbitrary integer shifts. The prefix multiplicities determine the occurrence keys and the set of keys of a given content.

[`width_pos`](../../Papers/QtKostka/WordKeys.lean#L41) · [`prefixContent`](../../Papers/QtKostka/WordPrefixes.lean#L22) · [`wordContent`](../../Papers/QtKostka/WordPrefixes.lean#L26) · [`wordContent_spec`](../../Papers/QtKostka/WordPrefixes.lean#L38) · [`sum_prefixContent`](../../Papers/QtKostka/WordPrefixes.lean#L69) · [`occurrenceHeight`](../../Papers/QtKostka/WordKeys.lean#L25) · [`contentKeys`](../../Papers/QtKostka/WordKeys.lean#L29) · [`mem_contentKeys`](../../Papers/QtKostka/WordKeys.lean#L71)

## Item A-10

Lines 4217 to 4227 · DEFINITION · Definition A.2

Compare contents by the least key of the symmetric difference and words by their successive prefix contents in reverse prefix order.

[`ContentBefore`](../../Papers/QtKostka/WordKeys.lean#L34) · [`contentBefore_iff_witness`](../../Papers/QtKostka/WordKeys.lean#L100) · [`contentBefore_iff`](../../Papers/QtKostka/WordKeys.lean#L127) · [`WordBefore`](../../Papers/QtKostka/WordOrder.lean#L21)

## Item A-11

Lines 4229 to 4231 · PROOF

Occurrence keys are distinct, have the right cardinality and depend as a set only on content. Increasing key lists give a linear order with the claimed comparison.

[`occurrenceHeight_eq_iff`](../../Papers/QtKostka/WordKeys.lean#L53) · [`image_wordKey`](../../Papers/QtKostka/WordOrder.lean#L133) · [`wordKey_injective`](../../Papers/QtKostka/WordOrder.lean#L140) · [`card_contentKeys`](../../Papers/QtKostka/ContentOrder.lean#L21) · [`keyList_injective`](../../Papers/QtKostka/ContentOrder.lean#L40) · [`contentBefore_iff_keyList_lt`](../../Papers/QtKostka/ContentOrder.lean#L90) · [`contentOrder`](../../Papers/QtKostka/ContentOrder.lean#L99)

## Item A-12

Lines 4231 to 4239 · PROOF

All prefixes recover the original word. Lexicographic comparison of prefix keys gives the required linear order.

[`word_eq_of_prefixes`](../../Papers/QtKostka/WordPrefixes.lean#L111) · [`wordOrderKey`](../../Papers/QtKostka/WordOrder.lean#L26) · [`wordOrderKey_injective`](../../Papers/QtKostka/WordOrder.lean#L31) · [`wordBefore_iff_key_lt`](../../Papers/QtKostka/WordOrder.lean#L41) · [`wordOrder`](../../Papers/QtKostka/WordOrder.lean#L59)

## Item A-13

Lines 4241 to 4259 · DEFINITION · (A.3)

Equation (A.3), each successive occurrence multiplies its value by the parameter. For a prefix, compare every next key with the one actually chosen to obtain the smaller-key set.

[`nextValue`](../../Papers/QtKostka/WordValues.lean#L26) · [`wordValue`](../../Papers/QtKostka/WordValues.lean#L30) · [`wordKey`](../../Papers/QtKostka/WordOrder.lean#L89) · [`nextKey`](../../Papers/QtKostka/WordValues.lean#L35) · [`wordContent_snoc`](../../Papers/QtKostka/WordPrefixes.lean#L96) · [`smallerKeys`](../../Papers/QtKostka/WordValues.lean#L39) · [`mem_smallerKeys`](../../Papers/QtKostka/WordValues.lean#L49) · [`wordValue_last`](../../Papers/QtKostka/WordValues.lean#L100)

## Item A-14

Lines 4260 to 4266 · PROOF · (A.4)

Equation (A.4), the diagonal is the product of the indicated differences over all steps. Every factor uses distinct letters and is a nonzero linear form. The degree is the sum of the smaller-key counts.

[`wordBlock`](../../Papers/QtKostka/WordDiagonal.lean#L22) · [`wordDelta`](../../Papers/QtKostka/WordDiagonal.lean#L27) · [`wordDegree`](../../Papers/QtKostka/WordDiagonal.lean#L32) · [`nextValue_injective`](../../Papers/QtKostka/WordValues.lean#L87) · [`nextKey_injective`](../../Papers/QtKostka/WordValues.lean#L43) · [`wordFactor_ne_zero`](../../Papers/QtKostka/WordDiagonal.lean#L42) · [`wordDelta_ne_zero`](../../Papers/QtKostka/WordDiagonal.lean#L49) · [`wordDelta_homogeneous`](../../Papers/QtKostka/WordDiagonal.lean#L63) · [`wordDelta_degree`](../../Papers/QtKostka/WordDiagonal.lean#L69)

## Item A-15

Lines 4268 to 4276 · DEFINITION

The evaluated word algebra is generated by the coordinates over the polynomial ring. Joint homogeneous evaluation describes its grading.

[`wordAlgebra`](../../Papers/QtKostka/WordAlgebra.lean#L31) · [`mem_wordAlgebra_iff`](../../Papers/QtKostka/WordAlgebra.lean#L57) · [`jointWordEval`](../../Papers/QtKostka/WordHomogeneous.lean#L28) · [`WordHomogeneous`](../../Papers/QtKostka/WordHomogeneous.lean#L32) · [`wordAlgebra_joint`](../../Papers/QtKostka/WordHomogeneous.lean#L79) · [`wordValue_homogeneous`](../../Papers/QtKostka/WordValues.lean#L83) · [`jointWordEval_homogeneous`](../../Papers/QtKostka/WordHomogeneous.lean#L97) · [`wordHomogeneous_iff`](../../Papers/QtKostka/WordHomogeneous.lean#L120)

## Item A-16

Lines 4281 to 4285 · CONSEQUENCE

Triangularity for the target order follows by neighboring interchanges from the order used for extension.

[`firstBasis`](../../Papers/QtKostka/WordBasis.lean#L60) · [`interchange`](../../Papers/QtKostka/Interchange.lean#L119) · [`wordInterpolation`](../../Papers/QtKostka/WordInterpolation.lean#L78)

## Item A-17

Lines 4287 to 4299 · RESULT · Lemma A.3

Lemma A.3, for equal totals strictly less than the alphabet size, a strict reversal after appending gives nonzero, nonproportional and relatively prime differences.

[`prefixDifference`](../../Papers/QtKostka/AppendForms.lean#L25) · [`appendDifference`](../../Papers/QtKostka/AppendForms.lean#L29) · [`IndependentLinearForms`](../../Papers/QtKostka/AppendForms.lean#L130) · [`appendLemma`](../../Papers/QtKostka/AppendForms.lean#L144)

## Item A-18

Lines 4301 to 4307 · PROOF

Every exponent is below the order of the parameter. The first form has a nonzero coefficient exactly at every differing count, hence at two or more letters.

[`prefix_count_lt`](../../Papers/QtKostka/AppendCounts.lean#L24) · [`content_exponent_lt`](../../Papers/QtKostka/AppendForms.lean#L122) · [`eval_prefixDifference`](../../Papers/QtKostka/AppendForms.lean#L34) · [`prefix_power_ne_iff`](../../Papers/QtKostka/AppendCounts.lean#L28) · [`two_different_counts`](../../Papers/QtKostka/AppendCounts.lean#L36) · [`prefix_two_variables`](../../Papers/QtKostka/AppendCounts.lean#L45)

## Item A-19

Lines 4309 to 4318 · PROOF

For the same appended letter equal old counts preclude reversal. Unequal counts yield a one-variable second form.

[`contentKeys_append`](../../Papers/QtKostka/WordOrder.lean#L93) · [`append_same_symmDiff`](../../Papers/QtKostka/KeyIntervals.lean#L81) · [`append_same_ne`](../../Papers/QtKostka/AppendCrossing.lean#L39) · [`append_same_form`](../../Papers/QtKostka/AppendCounts.lean#L52) · [`appendDifference_degree`](../../Papers/QtKostka/AppendForms.lean#L99)

## Item A-20

Lines 4320 to 4325 · PROOF

For different letters any outside difference prevents proportionality. With no outside difference the two signed discrepancies are opposite and nonzero.

[`eval_appendDifference_outside`](../../Papers/QtKostka/AppendForms.lean#L43) · [`appendDifference_not_dvd`](../../Papers/QtKostka/AppendForms.lean#L113) · [`sum_eq_on_differences`](../../Papers/QtKostka/AppendCrossing.lean#L54) · [`two_count_balance`](../../Papers/QtKostka/AppendCounts.lean#L57)

## Item A-21

Lines 4327 to 4337 · PROOF

The exclusive keys in each column are consecutive occurrence heights. Adding at the high ends preserves the two least heights in the growing case.

[`exclusive_keys`](../../Papers/QtKostka/KeyIntervals.lean#L32) · [`keyRun_least`](../../Papers/QtKostka/KeyIntervals.lean#L49) · [`keyRun_extend`](../../Papers/QtKostka/KeyIntervals.lean#L58) · [`compare_two`](../../Papers/QtKostka/AppendCrossing.lean#L62)

## Item A-22

Lines 4339 to 4355 · PROOF

Removing the two least keys either gives equal contents or shifts both least keys equally. Their tie order is unchanged.

[`card_keyRun`](../../Papers/QtKostka/KeyIntervals.lean#L26) · [`exclusive_keys`](../../Papers/QtKostka/KeyIntervals.lean#L32) · [`keyRun_remove`](../../Papers/QtKostka/KeyIntervals.lean#L69) · [`two_count_meet`](../../Papers/QtKostka/AppendCounts.lean#L74) · [`occurrenceHeight_succ_lt`](../../Papers/QtKostka/WordKeys.lean#L64)

## Item A-23

Lines 4357 to 4360 · PROOF

Both binary cases contradict reversal. Nonzero linear forms are irreducible, hence the two differences have no common nonunit divisor.

[`append_two_impossible`](../../Papers/QtKostka/AppendCrossing.lean#L78) · [`append_outside_difference`](../../Papers/QtKostka/AppendCrossing.lean#L126) · [`prefixDifference_degree`](../../Papers/QtKostka/AppendForms.lean#L88) · [`appendDifference_degree`](../../Papers/QtKostka/AppendForms.lean#L99) · [`irreducible_linear`](../../Papers/QtKostka/AppendForms.lean#L67) · [`appendLemma`](../../Papers/QtKostka/AppendForms.lean#L144)

## Item A-24

Lines 4362 to 4384 · RESULT · Lemma A.4

Lemma A.4, at each length from one through the alphabet size, multiply a homogeneous triangular prefix basis by the prescribed last blocks. Ordering by prefix content, next key and prefix word gives a homogeneous basis with the stated diagonal and zeros.

[`lastBlock`](../../Papers/QtKostka/WordExtension.lean#L23) · [`firstExtension`](../../Papers/QtKostka/WordExtension.lean#L28) · [`firstWordKey`](../../Papers/QtKostka/FirstWordOrder.lean#L20) · [`firstWordKey_lt_snoc`](../../Papers/QtKostka/FirstWordOrder.lean#L42) · [`FirstBasis`](../../Papers/QtKostka/WordBasis.lean#L50) · [`firstBasis`](../../Papers/QtKostka/WordBasis.lean#L60)

## Item A-25

Lines 4386 to 4391 · PROOF

Keys give a total first order. The prefix pullback sends the old algebra injectively into the extended one.

[`nextKey_injective`](../../Papers/QtKostka/WordValues.lean#L43) · [`firstWordKey_injective`](../../Papers/QtKostka/FirstWordOrder.lean#L27) · [`prefixPull`](../../Papers/QtKostka/WordAlgebra.lean#L65) · [`prefixPull_mem`](../../Papers/QtKostka/WordAlgebra.lean#L90) · [`prefixPull_injective`](../../Papers/QtKostka/WordAlgebra.lean#L103) · [`prefixInclusion`](../../Papers/QtKostka/WordRoots.lean#L72)

## Item A-26

Lines 4393 to 4405 · PROOF

Appending adds the size of the smaller-key set to the degree and multiplies the diagonal by its product. Evaluation has the prescribed homogeneous degree.

[`firstExtension_snoc`](../../Papers/QtKostka/WordExtension.lean#L58) · [`firstExtension_eval`](../../Papers/QtKostka/WordExtension.lean#L65) · [`wordDegree_snoc`](../../Papers/QtKostka/WordDiagonal.lean#L85) · [`wordDelta_snoc`](../../Papers/QtKostka/WordDiagonal.lean#L74) · [`firstExtension_homogeneous`](../../Papers/QtKostka/WordExtension.lean#L78) · [`firstExtension_diagonal`](../../Papers/QtKostka/WordExtension.lean#L91)

## Item A-27

Lines 4406 to 4410 · PROOF

All earlier points vanish by the prefix order or by one of the last-coordinate factors. This also covers equal prefix content with a different prefix word.

[`wordBefore_of_content`](../../Papers/QtKostka/FirstWordOrder.lean#L58) · [`firstExtension_vanish`](../../Papers/QtKostka/FirstWordOrder.lean#L89)

## Item A-28

Lines 4412 to 4416 · PROOF

Evaluating successively at all earlier words forces their coefficients to vanish and proves independence over the polynomial ring.

[`triangular_value`](../../Papers/QtKostka/WordLinear.lean#L25) · [`triangular_coeff_zero`](../../Papers/QtKostka/WordLinear.lean#L39) · [`triangular_independent`](../../Papers/QtKostka/WordLinear.lean#L57) · [`WordTriangular.independent`](../../Papers/QtKostka/WordBasis.lean#L31)

## Item A-29

Lines 4418 to 4436 · CLAIM

The monic polynomial has exactly the next-letter roots. The replacement rule has a divided-difference form and lifts to polynomial coefficients in the prefix algebra.

[`letterPolynomial`](../../Papers/QtKostka/WordRoots.lean#L25) · [`letterPolynomial_eval`](../../Papers/QtKostka/WordRoots.lean#L38) · [`letterPolynomial_roots_iff`](../../Papers/QtKostka/LetterUpdate.lean#L36) · [`nextValue_append_self`](../../Papers/QtKostka/WordRoots.lean#L44) · [`letterPolynomial_append`](../../Papers/QtKostka/WordRoots.lean#L50) · [`letterPolynomial_update`](../../Papers/QtKostka/LetterUpdate.lean#L23) · [`exists_letterPolynomial_lift`](../../Papers/QtKostka/WordRoots.lean#L103) · [`letterPolynomial_coeff_mem`](../../Papers/QtKostka/WordRoots.lean#L125)

## Item A-30

Lines 4438 to 4445 · PROOF

A monic relation of degree equal to the alphabet size annihilates the last coordinate. Reduction gives the spanning bound over the prefix algebra.

[`letterPolynomial_monic`](../../Papers/QtKostka/WordRoots.lean#L30) · [`letterPolynomial_degree`](../../Papers/QtKostka/WordRoots.lean#L34) · [`exists_monic_letterPolynomial`](../../Papers/QtKostka/WordRoots.lean#L137) · [`extendEval_eq_zero`](../../Papers/QtKostka/WordReduction.lean#L82) · [`exists_extendEval_degree`](../../Papers/QtKostka/WordReduction.lean#L92) · [`wordAlgebra_last_iff`](../../Papers/QtKostka/WordReduction.lean#L106) · [`linear_power_mem_extension_span`](../../Papers/QtKostka/WordSpan.lean#L38)

## Item A-31

Lines 4446 to 4458 · PROOF

For fixed prefix the monic last blocks have consecutive degrees starting at zero. They span the same module as the corresponding powers, giving the spanning assertion.

[`smallerKeys_card_bijective`](../../Papers/QtKostka/WordNewton.lean#L37) · [`blockPolynomial_degree`](../../Papers/QtKostka/WordNewton.lean#L58) · [`blockPolynomial_monic`](../../Papers/QtKostka/WordNewton.lean#L54) · [`monic_evaluations_span`](../../Papers/QtKostka/WordNewton.lean#L74) · [`blockPolynomial_span`](../../Papers/QtKostka/WordNewton.lean#L107) · [`extension_span_at`](../../Papers/QtKostka/PrefixTests.lean#L31) · [`firstExtension_span`](../../Papers/QtKostka/WordSpan.lean#L52)

## Item A-32

Lines 4460 to 4471 · RESULT · Lemma A.5

Lemma A.5, for adjacent points with relatively prime test differences, subtract a polynomial multiple of the later basis vector from the earlier one. The swapped order retains the basis, homogeneous degrees, diagonal and required zeros.

[`KeyNeighbors`](../../Papers/QtKostka/NeighborOrder.lean#L21) · [`CoprimeDifferences`](../../Papers/QtKostka/WordCorrection.lean#L25) · [`interchange`](../../Papers/QtKostka/Interchange.lean#L119)

## Item A-33

Lines 4473 to 4490 · PROOF

Apply the vanishing argument to a test times the earlier basis vector after subtracting the test value. The later diagonal divides each resulting product.

[`triangular_value`](../../Papers/QtKostka/WordLinear.lean#L25) · [`triangular_coeff_zero`](../../Papers/QtKostka/WordLinear.lean#L39) · [`triangular_dvd`](../../Papers/QtKostka/WordLinear.lean#L66) · [`neighbor_difference_dvd`](../../Papers/QtKostka/WordCorrection.lean#L31)

## Item A-34

Lines 4491 to 4494 · PROOF

For each prime one test multiplier avoids that prime. Every power dividing the diagonal divides the off-diagonal value, yielding the correction coefficient.

[`prime_power_test`](../../Papers/QtKostka/LetterUpdate.lean#L42) · [`dvd_of_two_multiples`](../../Papers/QtKostka/WordDivision.lean#L23) · [`neighbor_coefficient`](../../Papers/QtKostka/WordCorrection.lean#L49)

## Item A-35

Lines 4496 to 4504 · PROOF

Subtract the multiple of the later vector and keep every other vector. The new diagonal and all vanishing conditions hold after the swap.

[`KeyNeighbors.before`](../../Papers/QtKostka/NeighborOrder.lean#L29) · [`KeyNeighbors.after`](../../Papers/QtKostka/NeighborOrder.lean#L34) · [`KeyNeighbors.swap_lt`](../../Papers/QtKostka/NeighborOrder.lean#L49) · [`KeyNeighbors.swap_iff`](../../Papers/QtKostka/NeighborOrder.lean#L54) · [`correctFamily_self`](../../Papers/QtKostka/Interchange.lean#L26) · [`correctFamily_other`](../../Papers/QtKostka/Interchange.lean#L30) · [`correctFamily_triangular`](../../Papers/QtKostka/Interchange.lean#L71)

## Item A-36

Lines 4506 to 4511 · PROOF

A nonzero coefficient is homogeneous of the degree difference. The inverse correction preserves the span, and triangularity preserves independence.

[`homogeneous_quotient`](../../Papers/QtKostka/WordDivision.lean#L55) · [`homogeneous_multiplier`](../../Papers/QtKostka/WordDivision.lean#L69) · [`neighbor_homogeneous`](../../Papers/QtKostka/WordCorrection.lean#L60) · [`correctFamily_inverse`](../../Papers/QtKostka/Interchange.lean#L34) · [`correctFamily_span`](../../Papers/QtKostka/Interchange.lean#L58) · [`interchange_of_coprime`](../../Papers/QtKostka/Interchange.lean#L96)

## Item A-37

Lines 4513 to 4523 · RESULT · Lemma A.6

Lemma A.6, for every length up to the alphabet size the evaluated word algebra admits the prescribed homogeneous triangular basis.

[`HasWordBasis`](../../Papers/QtKostka/WordInterpolation.lean#L21) · [`wordInterpolation`](../../Papers/QtKostka/WordInterpolation.lean#L78)

## Item A-38

Lines 4525 to 4530 · PROOF

The empty word gives the constant basis. Extend inductively in the first order.

[`empty_word_basis`](../../Papers/QtKostka/WordInterpolation.lean#L25) · [`firstExtension_basis`](../../Papers/QtKostka/WordBasis.lean#L38)

## Item A-39

Lines 4530 to 4539 · PROOF

An inverted adjacent pair can be swapped while leaving the relative order of every other pair unchanged. Each step removes just that inversion. The process terminates with no repeated swap, and each pair still has its original relative order when chosen.

[`same_order_of_no_inversions`](../../Papers/QtKostka/WordSort.lean#L30) · [`exists_neighbor_inversion`](../../Papers/QtKostka/WordSort.lean#L46) · [`KeyNeighbors.swap_iff`](../../Papers/QtKostka/NeighborOrder.lean#L54) · [`orderInversions_swap`](../../Papers/QtKostka/WordSort.lean#L69) · [`sort_by_neighbors`](../../Papers/QtKostka/WordSort.lean#L84)

## Item A-40

Lines 4541 to 4551 · PROOF

Equal prefix contents make the two comparisons agree. An inversion requires distinct prefix contents and strict reversal of the two appended contents.

[`same_content_order`](../../Papers/QtKostka/PrefixTests.lean#L22) · [`append_before_iff`](../../Papers/QtKostka/WordValues.lean#L54) · [`appendContent_injective`](../../Papers/QtKostka/WordPrefixes.lean#L103) · [`reversed_word_contents`](../../Papers/QtKostka/FirstWordOrder.lean#L68)

## Item A-41

Lines 4553 to 4560 · PROOF

The first test sums all prefix coordinates times the parameter minus one. Each letter contributes its geometric sum. The second test is the last coordinate.

[`prefixTest`](../../Papers/QtKostka/WordDifferences.lean#L45) · [`prefixTest_mem`](../../Papers/QtKostka/WordDifferences.lean#L49) · [`wordCoord_mem`](../../Papers/QtKostka/WordAlgebra.lean#L36) · [`word_letter_sum`](../../Papers/QtKostka/PrefixTests.lean#L42) · [`word_letter_test`](../../Papers/QtKostka/PrefixTests.lean#L58) · [`sum_wordValue`](../../Papers/QtKostka/WordDifferences.lean#L32) · [`prefixTest_snoc`](../../Papers/QtKostka/WordDifferences.lean#L53)

## Item A-42

Lines 4561 to 4573 · PROOF

The two differences are exactly the forms of the append lemma. Every needed interchange is therefore valid.

[`prefixTest_sub`](../../Papers/QtKostka/WordDifferences.lean#L60) · [`lastCoord_sub`](../../Papers/QtKostka/WordDifferences.lean#L67) · [`reversed_coprime`](../../Papers/QtKostka/WordDifferences.lean#L74) · [`reorder_word_basis`](../../Papers/QtKostka/WordInterpolation.lean#L56) · [`wordInterpolation`](../../Papers/QtKostka/WordInterpolation.lean#L78)

## Item A-43

Lines 4578 to 4587 · PROOF · (A.5)

Equation (A.5), rectangle numbers strictly increase. The last equals the rectangle size. Adding the width gives the lower number or passes the last number, and the lower-neighbor map is strictly increasing on its domain.

[`rectangleNumber`](../../Papers/QtKostka/Rectangle.lean#L28) · [`rectangleNumber_strict`](../../Papers/QtKostka/Rectangle.lean#L60) · [`rectangleNumber_last`](../../Papers/QtKostka/Rectangle.lean#L87) · [`rectangleNumber_lower`](../../Papers/QtKostka/Rectangle.lean#L94) · [`rectangleNumber_bottom`](../../Papers/QtKostka/Rectangle.lean#L104) · [`lower_strict`](../../Papers/QtKostka/Rectangle.lean#L112)

## Item A-44

Lines 4589 to 4607 · DEFINITION · Definition A.7

Definition A.7. Cut each column just below each descent, label each box by its segment top and index by entries to obtain the word. Top offsets are their rectangle numbers, and other offsets are the rectangle size plus twice the width.

[`Uncut`](../../Papers/QtKostka/Segments.lean#L22) · [`segmentTop`](../../Papers/QtKostka/Segments.lean#L58) · [`segmentTop_eq_iff`](../../Papers/QtKostka/Segments.lean#L81) · [`top_lower_eq_iff`](../../Papers/QtKostka/Segments.lean#L107) · [`top_lower_of_cut`](../../Papers/QtKostka/Segments.lean#L117) · [`segmentWord`](../../Papers/QtKostka/SegmentWord.lean#L21) · [`segmentWord_apply`](../../Papers/QtKostka/SegmentWord.lean#L34) · [`fillingWord`](../../Papers/QtKostka/SegmentWord.lean#L25) · [`segmentOffsets`](../../Papers/QtKostka/SegmentWord.lean#L29)

## Item A-45

Lines 4609 to 4616 · PROOF · (A.6)

Equation (A.6), entries increase strictly down each segment, and the box label increases by one at each step down a column. The specialization sends each variable to the corresponding power of the field element.

[`entry_lt_lower`](../../Papers/QtKostka/SegmentInduction.lean#L51) · [`segment_entry_strict`](../../Papers/QtKostka/SegmentInduction.lean#L57) · [`boxLabel_lower`](../../Papers/QtKostka/SegmentValue.lean#L31) · [`segmentDepth_label`](../../Papers/QtKostka/SegmentValue.lean#L38) · [`segmentEval`](../../Papers/QtKostka/SegmentValue.lean#L22) · [`segmentEval_X`](../../Papers/QtKostka/SegmentValue.lean#L27)

## Item A-46

Lines 4617 to 4628 · PROOF · (A.7)

Equation (A.7), the occurrence number minus one is the depth, the key is the rectangle number paired with the segment top, and the value specializes to the filling coordinate.

[`segmentDepth_row`](../../Papers/QtKostka/SegmentInduction.lean#L121) · [`segmentWord_multiplicity`](../../Papers/QtKostka/SegmentWord.lean#L48) · [`segmentDepth_rectangle`](../../Papers/QtKostka/SegmentWord.lean#L57) · [`fillingWord_key`](../../Papers/QtKostka/SegmentWord.lean#L87) · [`segmentEval_nextValue`](../../Papers/QtKostka/SegmentValue.lean#L55) · [`segmentEval_at_entry`](../../Papers/QtKostka/SegmentValue.lean#L62) · [`fillingWord_specialization`](../../Papers/QtKostka/SegmentValue.lean#L75)

## Item A-47

Lines 4630 to 4634 · EXAMPLE · Example A.8

Example A.8, the square with reading word 3124 has descent at the first cell only and degree three. The segments, inverse positions and associated word 2312 are computed.

[`squareShape`](../../Papers/QtKostka/SquareShape.lean#L23) · [`squareT`](../../Papers/QtKostka/SquareFilling.lean#L17) · [`squareT_descents`](../../Papers/QtKostka/SquareFilling.lean#L34) · [`squareT_degree`](../../Papers/QtKostka/SquareKeys.lean#L64) · [`squareT_tops`](../../Papers/QtKostka/SquareFilling.lean#L61) · [`squareT_positions`](../../Papers/QtKostka/SquareFilling.lean#L31) · [`squareT_word`](../../Papers/QtKostka/SquareFilling.lean#L77)

## Item A-48

Lines 4634 to 4637 · EXAMPLE · Example A.8

Width two, rectangle numbers, four offsets and all four occurrence keys, with the first key coordinate unchanged by zero-based indexing.

[`squareShape_width`](../../Papers/QtKostka/SquareShape.lean#L39) · [`squareShape_numbers`](../../Papers/QtKostka/SquareShape.lean#L51) · [`squareT_offsets`](../../Papers/QtKostka/SquareFilling.lean#L83) · [`squareY`](../../Papers/QtKostka/SquareKeys.lean#L26) · [`square_keys`](../../Papers/QtKostka/SquareKeys.lean#L29)

## Item A-49

Lines 4639 to 4642 · RESULT · Lemma A.9

Lemma A.9, the total degree of the diagonal is the filling degree and its specialization is nonzero.

[`WordDegreeLemma`](../../Papers/QtKostka/WordDegree.lean#L57) · [`wordDegreeLemma`](../../Papers/QtKostka/WordDegree.lean#L64)

## Item A-50

Lines 4644 to 4651 · PROOF

For the entry in the chosen cell take the content of the preceding prefix. Its current key is the rectangle number paired with the segment top. The smaller-key count splits into attacks with inversions and cuts with lower position at or before the cell.

[`countsAt`](../../Papers/QtKostka/SegmentCounts.lean#L22) · [`countsAt_self`](../../Papers/QtKostka/SegmentCounts.lean#L32) · [`fillingWord_key`](../../Papers/QtKostka/SegmentWord.lean#L87) · [`card_smallerAt`](../../Papers/QtKostka/SegmentDegree.lean#L22) · [`smallerAt_budget`](../../Papers/QtKostka/SegmentDegree.lean#L33)

## Item A-51

Lines 4653 to 4661 · PROOF

A letter outside the tops has the larger offset and cannot contribute. In a different segment, the boxes already read form its top portion. The next height is the top number plus the prefix multiplicity times the width.

[`nextNumber`](../../Papers/QtKostka/SegmentKeys.lean#L20) · [`nextNumber_not_top`](../../Papers/QtKostka/NextOccurrence.lean#L23) · [`smallerAt_top`](../../Papers/QtKostka/SegmentKeys.lean#L65) · [`segment_initial`](../../Papers/QtKostka/NextOccurrence.lean#L33) · [`countsAt_card`](../../Papers/QtKostka/SegmentCounts.lean#L26) · [`next_at_first_unread`](../../Papers/QtKostka/NextOccurrence.lean#L42) · [`MatchesNext`](../../Papers/QtKostka/SegmentKeys.lean#L70)

## Item A-52

Lines 4662 to 4664 · PROOF

A segment starting later has larger first coordinate. Otherwise choose its last position strictly before the current box.

[`nextNumber_later`](../../Papers/QtKostka/LastBefore.lean#L23) · [`degreePair_of_nextNumber_le`](../../Papers/QtKostka/SegmentCompare.lean#L101) · [`degreePair_last`](../../Papers/QtKostka/SegmentCompare.lean#L51) · [`nextNumber_eq_iff`](../../Papers/QtKostka/SegmentCompare.lean#L115) · [`smallerAt_iff_number`](../../Papers/QtKostka/SegmentCompare.lean#L132) · [`smallerAt_ne`](../../Papers/QtKostka/SegmentKeys.lean#L40)

## Item A-53

Lines 4666 to 4678 · PROOF

Case (1), when the lower position comes later, an unread entry gives a height at most the upper number. An already read entry gives at least that number plus the width. Membership is equivalent to inversion.

[`matchesNext_unread`](../../Papers/QtKostka/SegmentKeys.lean#L96) · [`nextNumber_after`](../../Papers/QtKostka/SegmentKeys.lean#L104) · [`rectangleNumber_lt_next_iff`](../../Papers/QtKostka/Rectangle.lean#L119) · [`nextNumber_inside`](../../Papers/QtKostka/LastBefore.lean#L31)

## Item A-54

Lines 4680 to 4688 · PROOF

Case (2), a strictly earlier lower position forces a cut. Even at exhaustion the next height is at most that lower number and hence is strictly smaller.

[`nextNumber_cut`](../../Papers/QtKostka/LastBefore.lean#L55) · [`nextNumber_outside`](../../Papers/QtKostka/LastBefore.lean#L70) · [`matchesNext_cut`](../../Papers/QtKostka/SegmentKeys.lean#L85)

## Item A-55

Lines 4690 to 4693 · PROOF

Case (3), equality of the lower and current positions forces a cut and a strict inversion. The first coordinate is at most the upper number.

[`nextNumber_cut`](../../Papers/QtKostka/LastBefore.lean#L55) · [`nextNumber_outside`](../../Papers/QtKostka/LastBefore.lean#L70) · [`matchesNext_unread`](../../Papers/QtKostka/SegmentKeys.lean#L96)

## Item A-56

Lines 4695 to 4702 · PROOF

Every attack is in a different column and ends its preceding segment portion. Every descent with lower number at or before the current box ends a segment entirely before it. These exhaust the contributing segments without duplication.

[`nextNumber_inside`](../../Papers/QtKostka/LastBefore.lean#L31) · [`nextNumber_outside`](../../Papers/QtKostka/LastBefore.lean#L70) · [`degreePair_unique`](../../Papers/QtKostka/SegmentCompare.lean#L66) · [`degreePair_last`](../../Papers/QtKostka/SegmentCompare.lean#L51) · [`degreePair_smallerAt`](../../Papers/QtKostka/SegmentCompare.lean#L45) · [`smallerAt_degreePair`](../../Papers/QtKostka/SegmentCompare.lean#L127)

## Item A-57

Lines 4704 to 4715 · PROOF

For each entry the smaller-key count splits as the two stated cardinalities. Their sum over the boxes gives the degree of the word diagonal.

[`card_smallerAt`](../../Papers/QtKostka/SegmentDegree.lean#L22) · [`smallerAt_budget`](../../Papers/QtKostka/SegmentDegree.lean#L33) · [`fillingWord_degree_sum`](../../Papers/QtKostka/SegmentDegree.lean#L50) · [`fillingWord_degree`](../../Papers/QtKostka/SegmentDegree.lean#L60) · [`wordDelta_degree`](../../Papers/QtKostka/WordDiagonal.lean#L69)

## Item A-58

Lines 4717 to 4728 · PROOF

Each smaller key corresponds to a strictly earlier box at the specified depth. At exhaustion that position lies immediately below the segment and the rectangle bound ensures it is still in the diagram. Its label is the top label plus that depth.

[`next_exhausted`](../../Papers/QtKostka/NextOccurrence.lean#L70) · [`rectangleNumber_bottom`](../../Papers/QtKostka/Rectangle.lean#L104) · [`degreePair_matchesNext`](../../Papers/QtKostka/SegmentCompare.lean#L36) · [`matchesNext_depth`](../../Papers/QtKostka/SegmentKeys.lean#L75) · [`matchesNext_cut`](../../Papers/QtKostka/SegmentKeys.lean#L85) · [`segmentDepth_label`](../../Papers/QtKostka/SegmentValue.lean#L38) · [`smallerAt_specialization`](../../Papers/QtKostka/WordDegree.lean#L25)

## Item A-59

Lines 4729 to 4744 · PROOF

The specialized factor is the difference of powers at two distinct boxes. The labels lie in the range below the multiplicative order, so all the factors and their product are nonzero.

[`segmentEval_X`](../../Papers/QtKostka/SegmentValue.lean#L27) · [`fillingWord_specialization`](../../Papers/QtKostka/SegmentValue.lean#L75) · [`smallerAt_specialization`](../../Papers/QtKostka/WordDegree.lean#L25) · [`boxLabel_bounds`](../../Papers/QtKostka/Diagram.lean#L109) · [`readingValues_injective`](../../Papers/QtKostka/SegmentValue.lean#L49) · [`fillingWord_factor_ne_zero`](../../Papers/QtKostka/WordDegree.lean#L34) · [`fillingWord_delta_ne_zero`](../../Papers/QtKostka/WordDegree.lean#L42)

## Item A-60

Lines 4746 to 4751 · RESULT · Lemma A.10

Lemma A.10, every preceding filling is represented by a strictly earlier word under the offsets of the original filling, with every coordinate specializing to the required value.

[`EarlierWords`](../../Papers/QtKostka/EarlierWords.lean#L20) · [`earlierWords`](../../Papers/QtKostka/EarlierWords.lean#L28) · [`earlierConstruction`](../../Papers/QtKostka/Manuscript.lean#L116)

## Item A-61

Lines 4752 to 4752 · RESULT · Lemma A.10

Lemma A.10(1). With equal descent sets take the ordinary segment word of the earlier filling. The offsets agree and this word precedes the original one.

[`earlierWords`](../../Papers/QtKostka/EarlierWords.lean#L28) · [`earlier_segmentWord`](../../Papers/QtKostka/EarlierPrefix.lean#L94) · [`fillingWord_specialization`](../../Papers/QtKostka/SegmentValue.lean#L75) · [`earlierConstruction`](../../Papers/QtKostka/Manuscript.lean#L116)

## Item A-62

Lines 4753 to 4765 · RESULT · Lemma A.10, (A.8)

Lemma A.10(2), equation (A.8). At the first missing cut i let p be its lower position. Keep old tops before p, give p the top at i and use each later index itself. Indexing by the earlier entries produces the required earlier word.

[`earlierWords`](../../Papers/QtKostka/EarlierWords.lean#L28) · [`replacementCuts`](../../Papers/QtKostka/SegmentReplace.lean#L22) · [`replacement_letter`](../../Papers/QtKostka/SegmentReplace.lean#L87) · [`segmentWord_apply`](../../Papers/QtKostka/SegmentWord.lean#L34) · [`subset_replacementCuts`](../../Papers/QtKostka/SegmentReplace.lean#L31) · [`segmentEval_wordValue`](../../Papers/QtKostka/SegmentValue.lean#L69) · [`replacement_word_before`](../../Papers/QtKostka/SegmentChange.lean#L58) · [`earlierConstruction`](../../Papers/QtKostka/Manuscript.lean#L116)

## Item A-63

Lines 4767 to 4781 · PROOF

Equal descent sets give identical runs and common offsets. The two prefix key sets are exactly the cell keys with entries in the prefix.

[`fillingWord_specialization`](../../Papers/QtKostka/SegmentValue.lean#L75) · [`fillingWord_key`](../../Papers/QtKostka/SegmentWord.lean#L87) · [`mem_filling_keys`](../../Papers/QtKostka/ReplacementBand.lean#L49) · [`prefixKeys_segmentWord`](../../Papers/QtKostka/SegmentPrefix.lean#L44)

## Item A-64

Lines 4783 to 4792 · PROOF

At the largest moved label the inverse positions have the stated order. Longer prefixes agree. Each of the two directional key differences is the singleton specified by the other position.

[`position_key_difference`](../../Papers/QtKostka/EarlierPrefix.lean#L21) · [`entry_above_difference`](../../Papers/QtKostka/EarlierPrefix.lean#L31) · [`equal_segment_prefixes`](../../Papers/QtKostka/EarlierPrefix.lean#L52) · [`exclusive_prefix_key`](../../Papers/QtKostka/ReplacementRuns.lean#L27) · [`cellKey_strict`](../../Papers/QtKostka/SegmentPrefix.lean#L25) · [`earlier_segment_content`](../../Papers/QtKostka/EarlierPrefix.lean#L68) · [`earlier_segmentWord`](../../Papers/QtKostka/EarlierPrefix.lean#L94)

## Item A-65

Lines 4794 to 4799 · PROOF

The least differing descent belongs to the original filling. Its lower cell starts a new segment, while in the earlier filling the edge is increasing.

[`descentKey_lt_iff`](../../Papers/QtKostka/DescentOrder.lean#L34) · [`top_lower_of_cut`](../../Papers/QtKostka/Segments.lean#L117) · [`entry_lt_lower`](../../Papers/QtKostka/SegmentInduction.lean#L51) · [`replacementCuts`](../../Papers/QtKostka/SegmentReplace.lean#L22) · [`replacement_letter`](../../Papers/QtKostka/SegmentReplace.lean#L87) · [`segmentWord_apply`](../../Papers/QtKostka/SegmentWord.lean#L34)

## Item A-66

Lines 4801 to 4807 · PROOF

Letters above the numeric threshold p occur only at their own boxes. The letter p is absent because earlier tops are at most their own indices and the new top at p is strictly smaller. Other runs truncate just before p, with the run through i extended by p.

[`replacement_letter`](../../Papers/QtKostka/SegmentReplace.lean#L87) · [`uncut_top`](../../Papers/QtKostka/Segments.lean#L62) · [`Uncut.top_le`](../../Papers/QtKostka/Segments.lean#L66) · [`replacement_singleton`](../../Papers/QtKostka/ReplacementRuns.lean#L72) · [`replacement_truncated`](../../Papers/QtKostka/ReplacementRuns.lean#L48) · [`replacement_joined`](../../Papers/QtKostka/ReplacementRuns.lean#L58) · [`le_of_segment_cut`](../../Papers/QtKostka/SegmentCounts.lean#L59)

## Item A-67

Lines 4809 to 4814 · CLAIM

Claim. Entries increase down every replacement run. The joined edge increases and every other uncut edge has lower endpoint before p, so its upper endpoint precedes the first differing descent.

[`lt_of_lower_lt`](../../Papers/QtKostka/SegmentReplace.lean#L41) · [`replacement_uncut_edge`](../../Papers/QtKostka/ReplacementRuns.lean#L84) · [`subset_replacementCuts`](../../Papers/QtKostka/SegmentReplace.lean#L31) · [`entry_lt_lower`](../../Papers/QtKostka/SegmentInduction.lean#L51) · [`segment_entry_strict`](../../Papers/QtKostka/SegmentInduction.lean#L57)

## Item A-68

Lines 4816 to 4829 · PROOF

Depth gives the occurrence number minus one. Hence the specialized value at each earlier entry is the power indexed by its own box label, as required.

[`segmentWord_multiplicity`](../../Papers/QtKostka/SegmentWord.lean#L48) · [`segmentDepth_label`](../../Papers/QtKostka/SegmentValue.lean#L38) · [`segmentEval_X`](../../Papers/QtKostka/SegmentValue.lean#L27) · [`segmentEval_wordValue`](../../Papers/QtKostka/SegmentValue.lean#L69)

## Item A-69

Lines 4831 to 4840 · PROOF

The old and replacement keys agree before p. At p the first coordinate stays fixed and the new second coordinate is the top at i. Later boxes use their own offsets and indices.

[`fillingWord_key`](../../Papers/QtKostka/SegmentWord.lean#L87) · [`replacement_key_before`](../../Papers/QtKostka/SegmentChange.lean#L29) · [`replacement_key_at`](../../Papers/QtKostka/SegmentChange.lean#L37) · [`replacement_key_after`](../../Papers/QtKostka/SegmentChange.lean#L46)

## Item A-70

Lines 4841 to 4851 · PROOF

Later offsets exceed the height at p. All keys below that height agree, and the new key there has the smaller second coordinate. The least difference belongs to the replacement set, so its content and word come first.

[`rectangleNumber_strict`](../../Papers/QtKostka/Rectangle.lean#L60) · [`replacement_band`](../../Papers/QtKostka/ReplacementBand.lean#L56) · [`replacement_least`](../../Papers/QtKostka/ReplacementBand.lean#L108) · [`replacement_word_before`](../../Papers/QtKostka/SegmentChange.lean#L58)

## Item A-71

Lines 4853 to 4877 · PROOF

A jointly homogeneous representative specializes in its coefficient variables to a polynomial of bounded degree. Its value on the filling is the nonzero specialized diagonal.

[`wordInterpolation`](../../Papers/QtKostka/WordInterpolation.lean#L78) · [`WordHomogeneous`](../../Papers/QtKostka/WordHomogeneous.lean#L32) · [`specializeWord`](../../Papers/QtKostka/WordSpecialization.lean#L24) · [`specializeWord_homogeneous`](../../Papers/QtKostka/WordSpecialization.lean#L49) · [`specializeWord_eval`](../../Papers/QtKostka/WordSpecialization.lean#L57) · [`fillingWord_specialization`](../../Papers/QtKostka/SegmentValue.lean#L75) · [`wordDegreeLemma`](../../Papers/QtKostka/WordDegree.lean#L64) · [`separating`](../../Papers/QtKostka/Separating.lean#L28)

## Item A-72

Lines 4878 to 4885 · PROOF

The very same polynomial vanishes at every earlier filling by evaluation on the earlier words.

[`earlierWords`](../../Papers/QtKostka/EarlierWords.lean#L28) · [`wordBefore_iff_key_lt`](../../Papers/QtKostka/WordOrder.lean#L41) · [`specializeWord_eval`](../../Papers/QtKostka/WordSpecialization.lean#L57) · [`separating`](../../Papers/QtKostka/Separating.lean#L28)

## Item A-73

Lines 4887 to 4895 · EXAMPLE · Example A.11

Example A.11, the four smaller-key sets, counts and next keys before the last occurrence, all three factors of the diagonal and its degree.

[`square_smaller`](../../Papers/QtKostka/SquareKeys.lean#L41) · [`square_before_last`](../../Papers/QtKostka/SquareKeys.lean#L49) · [`square_prefix`](../../Papers/QtKostka/ExampleDiagonal.lean#L20) · [`square_diagonal`](../../Papers/QtKostka/ExampleDiagonal.lean#L34) · [`square_wordDegree`](../../Papers/QtKostka/SquareKeys.lean#L58) · [`squareT_degree`](../../Papers/QtKostka/SquareKeys.lean#L64)

## Item A-74

Lines 4895 to 4900 · EXAMPLE · Example A.11

All four box labels, the product of the three stated scalar differences and its nonvanishing.

[`squareShape_labels`](../../Papers/QtKostka/SquareShape.lean#L100) · [`square_delta_specialized`](../../Papers/QtKostka/ExampleDiagonal.lean#L68)

## Item A-75

Lines 4901 to 4906 · EXAMPLE · Example A.11

The filling 1423 has its sole descent at the second box and precedes 3124. The changed edge, assigned letters, word 1142, least differing key and word order are computed.

[`squareS`](../../Papers/QtKostka/SquareFilling.lean#L24) · [`squareS_descents`](../../Papers/QtKostka/SquareFilling.lean#L40) · [`squareS_earlier`](../../Papers/QtKostka/SquareFilling.lean#L90) · [`squareShape_lower`](../../Papers/QtKostka/SquareShape.lean#L78) · [`squareT_tops`](../../Papers/QtKostka/SquareFilling.lean#L61) · [`squareS_letters`](../../Papers/QtKostka/SquareFilling.lean#L99) · [`squareS_word`](../../Papers/QtKostka/SquareFilling.lean#L107) · [`square_keys_replacement`](../../Papers/QtKostka/SquareKeys.lean#L35) · [`square_least_key`](../../Papers/QtKostka/SquareKeys.lean#L69) · [`square_word_before`](../../Papers/QtKostka/SquareKeys.lean#L80)

## Item A-76

Lines 4907 to 4913 · EXAMPLE · Example A.11

Evaluation at the replacement word gives the specified four powers and exactly the earlier filling coordinates.

[`square_prefix_replacement`](../../Papers/QtKostka/ExampleDiagonal.lean#L27) · [`square_replacement_values`](../../Papers/QtKostka/ExampleDiagonal.lean#L53) · [`squareS_coordinates`](../../Papers/QtKostka/ExampleDiagonal.lean#L60) · [`square_replacement_specialization`](../../Papers/QtKostka/ExampleDiagonal.lean#L90)
