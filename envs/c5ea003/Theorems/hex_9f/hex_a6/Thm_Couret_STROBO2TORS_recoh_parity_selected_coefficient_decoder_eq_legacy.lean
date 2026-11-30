-- Prove2me | Theorems.hex_9f.hex_a6.Thm_Couret_STROBO2TORS_recoh_parity_selected_coefficient_decoder_eq_legacy
-- name    : Couret.STROBO2TORS.recoh_parity_selected_coefficient_decoder_eq_legacy
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:29:30.909563+00:00
-- url     : https://prove2.me/theorems/9fa63c5d-6ccb-42af-938b-6625675b5389
-- title:
--   Parity-selected decoding agrees with the reindexed legacy decoder
-- statement:
--   Let $G=\prod_{j<d}\mathbb Z/q_j\mathbb Z$ for positive natural moduli $q_j$. For arbitrary square entries $E$ and sparse coefficient lists $L$ indexed by the parity-selected bank, let $L^{\rm old}$ be their transport through the specified equivalence to the legacy selected-bank indices. Then
--
--   $$\operatorname{ParityDecoder}(q,E,L)=\operatorname{SelectedDecoder}(q,E,L^{\rm old}).$$
--
--   This is equality for all inputs, including malformed ones.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/RecohParityDecoder.lean, lines 534–545; source file SHA-256 9726528ae3811835f453edf79765026c8ce160b6454c01ab77b6971e40840b98; theorem Couret.STROBO2TORS.recoh_parity_selected_coefficient_decoder_eq_legacy

import Aesop
import Definitions.hex_37.hex_07.Def_Couret_RecohParityDecoder_e5701300ff06
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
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
import Theorems.hex_77.hex_3d.Thm_Couret_STROBO2TORS_recoh_mem_parity_selected_coefficient_decoder_iff
import Theorems.hex_9a.hex_c9.Thm_Couret_STROBO2TORS_recoh_mem_selected_coefficient_decoder_iff
import Theorems.hex_91.hex_25.Thm_Couret_STROBO2TORS_recoh_parity_selected_input_format_iff_legacy
import Theorems.hex_34.hex_72.Thm_Couret_STROBO2TORS_recoh_parity_selected_observation_iff_legacy
import Definitions.hex_61.hex_59.Def_Couret_RecohSelectedDecoder_a1594570d3fe
import Definitions.hex_a2.hex_06.Def_Couret_RecohParityOrbitRefinement_49bc5e3f0a8c
import Definitions.hex_f1.hex_35.Def_Couret_RecohParitySelector_0eb69704c517

set_option autoImplicit false

/-!
Coefficient decoding from the compact parity family.

The generic bridge uses a proved cover modulo two-torsion, the historical
sign-recovery specification and the exact integer observation checker.
The new candidate construction is an image of the parity family, not the
historical edge-triple enumeration. Definitions enumerate neither G nor
its two-torsion subgroup. Complex values occur only in the specification.
-/

namespace Couret.STROBO2TORS

variable {G I J : Type*} [AddCommGroup G] [DecidableEq G]

local notation "H₂" => recohTorsionSubgroup (G := G) 2













variable [Fintype I]







section CyclicSelected

open scoped BigOperators

variable {d : ℕ} (q : Fin d → ℕ) [∀ i, NeZero (q i)]

theorem recoh_parity_selected_coefficient_decoder_eq_legacy
    (entries : List (((i : Fin d) → ZMod (q i)) × ℕ))
    (terms : RecohParitySelectedBankIndex q entries → RecohSparseTerms) :
    recohParitySelectedCoefficientDecoder q entries terms =
      recohSelectedCoefficientDecoder q entries (recohParitySelectedLegacyTerms q entries terms) := by sorry






end CyclicSelected

end Couret.STROBO2TORS
