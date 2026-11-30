-- Prove2me | Theorems.hex_f4.hex_53.Thm_GlobalTheory_T_zlSpan_image_continuous_rep_finite
-- name    : GlobalTheory.T.zlSpan_image_continuous_rep_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:18:09.48511+00:00
-- url     : https://prove2.me/theorems/f4534436-fb9c-540e-b010-aba50bca9dae
-- title:
--   T: zl Span image continuous rep finite
-- statement:
--   The T construction uses the zl Span image continuous rep finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZlSpanImageContinuousRepFiniteStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZlSpanImageContinuousRepFiniteStatement.lean#L8-L9

import Mathlib
import Definitions.hex_28.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlSpanImageContinuousRepFinite
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_d2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlSpanImageContinuousRepFiniteStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.zlSpan_image_continuous_rep_finite : ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] (a : ℕ) (r : Γ →* GL (Fin a) (PadicAlgCl l)), Continuous r → ∃ t : Finset Γ, ∀ f : Γ →₀ ℤ_[l], ∃ f' : Γ →₀ ℤ_[l], f'.support ⊆ t ∧ (f.sum fun h c => ((algebraMap ℚ_[l] (PadicAlgCl l)) (c : ℚ_[l])) • ((r h : GL (Fin a) (PadicAlgCl l)) : Matrix (Fin a) (Fin a) (PadicAlgCl l))) = (f'.sum fun h c => ((algebraMap ℚ_[l] (PadicAlgCl l)) (c : ℚ_[l])) • ((r h : GL (Fin a) (PadicAlgCl l)) : Matrix (Fin a) (Fin a) (PadicAlgCl l))) := by sorry
