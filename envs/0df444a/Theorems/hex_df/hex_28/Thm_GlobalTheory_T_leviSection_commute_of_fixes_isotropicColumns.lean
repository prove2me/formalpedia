-- Prove2me | Theorems.hex_df.hex_28.Thm_GlobalTheory_T_leviSection_commute_of_fixes_isotropicColumns
-- name    : GlobalTheory.T.leviSection_commute_of_fixes_isotropicColumns
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:44:09.105486+00:00
-- url     : https://prove2.me/theorems/df287d43-3615-54aa-91c8-80b4d27ce1b2
-- title:
--   T: levi Section commute of fixes isotropic Columns
-- statement:
--   The T construction uses the levi Section commute of fixes isotropic Columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSectionCommuteOfFixesIsotropicColumnsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSectionCommuteOfFixesIsotropicColumnsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_af.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionCommuteOfFixesIsotropicColumns
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_e6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionCommuteOfFixesIsotropicColumnsStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.leviSection_commute_of_fixes_isotropicColumns : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (j m : ℕ) (C D : Matrix (Fin n) (Fin j) E) (Z : Matrix (Fin n) (Fin m) E) (J₀ : Matrix (Fin m) (Fin m) E), Fr σ J C D Z J₀ → ∀ lv : GL (Fin j) (AF F ⊗[F] E) →* GAd σ J, IsLv σ J C D Z lv → ∀ α, ∀ x ∈ (fixG σ J C ⊓ fixG σ J D : Subgroup (GAd σ J)), lv α * x = x * lv α := by sorry
