-- Prove2me | Theorems.hex_e5.hex_d0.Thm_P2M_GlobalTheory_Glob_IntegralWittCoefficients_at_iff__a46876d546dc
-- name    : P2M_GlobalTheory_Glob_IntegralWittCoefficients_at_iff__a46876d546dc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:38.953248+00:00
-- url     : https://prove2.me/theorems/e5d0c833-3b0e-5eb0-a41d-fc25fdf51354
-- title:
--   P2 M Global Theory Glob Integral Witt Coefficients at iff  a46876d546dc: P2 M Global Theory Glob Integral Witt Coefficients at iff  a46876d546dc
-- statement:
--   The P2 M Global Theory Glob Integral Witt Coefficients at iff  a46876d546dc construction uses the P2 M Global Theory Glob Integral Witt Coefficients at iff  a46876d546dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDiscriminantTwelfthRootOfIdeal.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDiscriminantTwelfthRootOfIdeal.lean#L48-L49

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_83.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDiscriminantTwelfthRootOfIdeal
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients

theorem P2M_GlobalTheory_Glob_IntegralWittCoefficients_at_iff__a46876d546dc (D : D7) {p : ℕ} [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p) :
    GL3Theta.At D cc δ g ↔ At D cc δ ⟨g.lam, g.abelian₂, g.C, g.wq, g.ex⟩ := by sorry

alias «GlobalTheory».«Glob».«IntegralWittCoefficients».«at_iff'» := P2M_GlobalTheory_Glob_IntegralWittCoefficients_at_iff__a46876d546dc
