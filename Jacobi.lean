import Jacobi.Flow
import Jacobi.Truncated
import Jacobi.Linear
import Jacobi.ConstantFactor

/-! The main results of the manuscript. The commands below print the axioms on which each proof rests. -/

-- Theorem 1
#print axioms Jacobi.jacobi_transform
-- Corollary 2 (a), and at a fixed error
#print axioms Jacobi.gate_count
#print axioms Jacobi.gate_count_fixed
-- Corollary 2 (b), and at a fixed error, from the property `LinearFourier` of the Fourier transform of linear size
#print axioms Jacobi.LinearFourier.operation_count
#print axioms Jacobi.LinearFourier.operation_count_fixed
-- Proposition 3
#print axioms Jacobi.lower_bound
-- Theorem 4 (a), (b), (c)
#print axioms Jacobi.S_eq
#print axioms Jacobi.phase
#print axioms Jacobi.V_eq_S
-- Theorem 5
#print axioms Jacobi.remainder_bound
-- Theorem 6
#print axioms Jacobi.constant_factor
-- Theorem 7
#print axioms Jacobi.product_formula
