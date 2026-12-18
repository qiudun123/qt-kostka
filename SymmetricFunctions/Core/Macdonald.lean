module

public import SymmetricFunctions.Macdonald
public import SymmetricFunctions.ModifiedKostka
public import SymmetricFunctions.DeltaOperator
public import SymmetricFunctions.D0SchurFlags
public import SymmetricFunctions.ParameterMatrixSpecialization

/-! # Modified Macdonald polynomials and spectral operators

The q- and t-scaled D0 Schur dominance flags and leading coordinates are available here, together with polynomial-origin matrix injectivity over the parameter field. These are the existing proved interfaces, without evaluating the whole rational-function field at a pole.

The modified basis is normalized by the implemented Schur flags and evaluation at one. Pi and nabla are linear equivalences over Q(q,t); Delta and Delta-prime use B_mu and B_mu-1. Theta includes its constant-input branch. Finite elementary/complete inversion retains all original hypotheses. The D_1 convolution currently uses marked-polynomial models and is exported by Models.MarkedPolynomials.
-/
