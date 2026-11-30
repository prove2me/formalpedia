-- Prove2me | Theorems.hex_73.hex_85.Thm_Couret_STROBO2TORS_recoh_cyclic_observed_bank_injective
-- name    : Couret.STROBO2TORS.recoh_cyclic_observed_bank_injective
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:44:25.028194+00:00
-- url     : https://prove2.me/theorems/738511c9-3aa9-4d96-961c-d863137e5938
-- title:
--   The canonical cyclic observed bank reconstructs every triple
-- statement:
--   Let $d\in\mathbb N$, let $q_0,\ldots,q_{d-1}$ be positive integers, and put $G=\prod_{j<d}\mathbb Z/q_j\mathbb Z$. The canonical bank consists of a two-primary character for every even coordinate and a three-primary character for every coordinate divisible by three when an even coordinate exists. With $\operatorname{Obs}$ comprising the full ordered square and all bank readings,
--
--   $$\operatorname{Obs}\text{ is injective on the three-element supports of }G.$$
--
--   This gives a uniform reconstruction bank for any product of nonzero cyclic moduli.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/RecohCyclicCoefficientDecoder.lean, lines 98–124; source file SHA-256 28a7b086d267426fb1e0879ed74d17a1d11a1d82cadf2b7320c0a89680767395; theorem Couret.STROBO2TORS.recoh_cyclic_observed_bank_injective

import Aesop
import Definitions.hex_0a.hex_dc.Def_Couret_RecohCyclicCoefficientDecoder_9d7602a6d6c9
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Theorems.hex_57.hex_b7.Thm_Couret_STROBO2TORS_recoh_cyclic_primary_observation_injective
import Theorems.hex_cd.hex_0d.Thm_Couret_STROBO2TORS_recoh_square_injective_of_trivial_two_torsion
import Definitions.hex_a4.hex_8d.Def_Couret_RecohCoefficientDecoder_a5265698d3d8
import Definitions.hex_52.hex_bc.Def_Couret_RecohTypedObservation_b23b2e33136b
import Definitions.hex_64.hex_88.Def_Couret_RecohCyclicPrimaryBank_92b8732c410a

set_option autoImplicit false

/-!
An instantiated RECOH decoder on typed observations of cyclic products.

The user supplies only the moduli, labelled square entries, and the observed
coefficient lists.  The primary parameters, exponent encoders, binary
coordinates, doubling solver, square-value function and its covering set
are constructed here.  Their correctness contracts are all discharged.

There is one binary slot for every even factor. Ternary slots occur only
when some factor is even, exactly as for the fixed bank in the Python
decoder. The input guard also imposes moduli at least two, group order at
least three, and the typed numeric/uniqueness checks of its observation
readers. JSON syntax, machine execution and serialization remain separate.
-/

namespace Couret.STROBO2TORS

open scoped BigOperators

variable {d : ℕ} (q : Fin d → ℕ) [∀ i, NeZero (q i)]

theorem recoh_cyclic_observed_bank_injective :
    Function.Injective (fun S :
      {S : Finset ((i : Fin d) → ZMod (q i)) // S.card = 3} =>
      recohObservation (recohCyclicObservedBank q) S.1) := by sorry




























end Couret.STROBO2TORS
