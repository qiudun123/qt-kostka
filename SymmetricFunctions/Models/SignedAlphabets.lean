module

public import SymmetricFunctions.SignedAlphabet
public import SymmetricFunctions.SignedAlphabetSigns
public import SymmetricFunctions.SignedAlphabetProducts
public import SymmetricFunctions.FundamentalCoefficientMatrix
public import SymmetricFunctions.FundamentalSymmetricCompatibility

/-! # Signed alphabets with negative-reflexive comparison

The relation permits negative letters to precede themselves. The order a-minus < a-plus and the Precedes relation have separate purposes. These definitions support superization and relation-labeled models without changing the ordinary positive-label convention.

The fundamental polynomials use the same signed comparison. For ordinary words,
`FundamentalPolynomials.wordExponent_apply` counts the fibers and
`FundamentalPolynomials.prod_X_eq_monomial` identifies the product of the letters.
The weighted shuffle and alternating sums realize products and power sums
for arbitrary weights on a finite ordered signed alphabet.
-/
