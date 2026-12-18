module

public import SymmetricFunctions.GlobalHall
public import SymmetricFunctions.HallDuality
public import SymmetricFunctions.HallPerp
public import SymmetricFunctions.HallPerpIdentities
public import SymmetricFunctions.SchurHall
public import SymmetricFunctions.SchurPieri

/-! # The Hall form and multiplication adjoints

The Hall form has power-sum normalization <p_lambda,p_mu>=z_lambda delta_lambda,mu. The complete and monomial bases are already proved dual; Schur functions are orthonormal. This implementation uses a commutative rational algebra. A generic integral Hall pairing would require a separate construction and compatibility proof.
-/
