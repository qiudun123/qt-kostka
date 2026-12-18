module

public import SymmetricFunctions.FiniteAlphabet
public import SymmetricFunctions.Stable
public import SymmetricFunctions.Grading
public import SymmetricFunctions.GradedProjection
public import SymmetricFunctions.HomogeneousSpecialization
public import SymmetricFunctions.Coefficients
public import SymmetricFunctions.FirstPositions
public import SymmetricFunctions.TypeAHecke

/-! # Stable symmetric functions and finite specialization

The stable algebra is free on e_1,e_2,... over the stated coefficient semiring. Its weighted grading gives e_i degree i. Finite specialization uses actual symmetric polynomial subalgebras; injectivity requires a support or degree bound. See LeanSF.SymmetricFunction.eq_iff_specialize and specialize_injOn_supportedBelow.
-/
