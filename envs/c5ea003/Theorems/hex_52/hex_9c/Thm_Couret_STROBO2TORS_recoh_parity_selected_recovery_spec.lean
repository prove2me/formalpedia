-- Prove2me | Theorems.hex_52.hex_9c.Thm_Couret_STROBO2TORS_recoh_parity_selected_recovery_spec
-- name    : Couret.STROBO2TORS.recoh_parity_selected_recovery_spec
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:29:09.916864+00:00
-- url     : https://prove2.me/theorems/529c1239-e6c6-41c3-8467-554319d35410
-- title:
--   Parity-selected coefficient equality correctly recovers translations
-- statement:
--   Let $G=\prod_{j<d}\mathbb Z/q_j\mathbb Z$ for positive natural moduli $q_j$. Let $E$ be arbitrary sparse square entries and $L_i$ coefficient lists for the parity-selected bank, each with exponent below its assigned primary degree. Let $o$ be their interpreted square and character values. Use the canonical binary coordinates of $H$; for a base support $B$, form bit zero when its exact binary coefficient reading equals the observed list and one otherwise, and translate $B$ by the inverse coordinate vector. Calling this map $r$,
--
--   $$|B|=3\Longrightarrow|r(B)|=3,$$
--   $$|B|=3,\ u\in H,\operatorname{Obs}(B+u)=o\Longrightarrow r(B)=B+u.$$
--
--   No full input-format hypothesis is needed.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/RecohParityDecoder.lean, lines 291–327; source file SHA-256 9726528ae3811835f453edf79765026c8ce160b6454c01ab77b6971e40840b98; theorem Couret.STROBO2TORS.recoh_parity_selected_recovery_spec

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
import Theorems.hex_88.hex_b7.Thm_Couret_STROBO2TORS_recoh_coefficient_sign_bools_exact
import Theorems.hex_fc.hex_9d.Thm_Couret_STROBO2TORS_recoh_cyclic_binary_bank_sign_coordinates
import Theorems.hex_5f.hex_16.Thm_Couret_STROBO2TORS_recoh_cyclic_binary_probe_nonzero
import Theorems.hex_de.hex_74.Thm_Couret_STROBO2TORS_recoh_indexed_boolean_recovery_spec
import Theorems.hex_84.hex_ab.Thm_Couret_STROBO2TORS_recoh_selected_bank_encoding_interpret
import Theorems.hex_36.hex_e7.Thm_Couret_STROBO2TORS_recoh_selected_bank_prime
import Theorems.hex_b9.hex_2a.Thm_Couret_STROBO2TORS_recoh_selected_bank_root_primitive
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

theorem recoh_parity_selected_recovery_spec
    (entries : List (((i : Fin d) → ZMod (q i)) × ℕ))
    (terms : RecohParitySelectedBankIndex q entries → RecohSparseTerms)
    (hred : ∀ i, RecohCoefficientsReduced
      (recohParitySelectedBankPrime q entries i)
      (recohParitySelectedBankDepth q entries i) (terms i)) :
    RecohTranslationRecoverySpec (recohParitySelectedObservedBank q entries)
      (recohParitySelectedTypedObservation q entries terms)
      (recohIndexedRecoverSupport (recohProductTwoCoordinates q)
        (recohCoefficientSignBools Sum.inl (recohParitySelectedBankPrime q entries)
          (recohParitySelectedBankDepth q entries)
          (recohParitySelectedBankEncoding q entries) terms)) := by sorry
































end CyclicSelected

end Couret.STROBO2TORS
