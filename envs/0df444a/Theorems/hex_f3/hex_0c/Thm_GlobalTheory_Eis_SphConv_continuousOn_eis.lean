-- Prove2me | Theorems.hex_f3.hex_0c.Thm_GlobalTheory_Eis_SphConv_continuousOn_eis
-- name    : GlobalTheory.Eis.SphConv.continuousOn_eis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:09:23.093026+00:00
-- url     : https://prove2.me/theorems/f30c49cb-c3c7-5650-8fa7-9167a11d23e2
-- title:
--   Sph Conv: continuous On eis
-- statement:
--   The Sph Conv construction uses the continuous On eis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EisValueAtIffEisPoleLE.lean#L256-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EisValueAtIffEisPoleLE.lean#L256-L258

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
variable {V} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle}
variable {Φ Ψ E : ℂ → GA D (dblSp V) → ℂ} {φ ψ : GA D (dblSp V) → ℂ} {U : Set ℂ} {s s₀ : ℂ} {n : ℤ} {k : ℕ}
variable (hμ : IsHeckeChar D μ) (hI : HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a)) (hs : SphConv V a)
variable (hc : ContinuousOn (fun x : ℂ × GA D (dblSp V) => Φ x.1 x.2) (rightOf (V.rank / 2) ×ˢ univ))
  (hl : ∀ s : ℂ, (V.rank : ℝ) / 2 < s.re → Φ s ∈ degPS V a μ s)
include hμ hI hs hc hl
omit hμ

theorem GlobalTheory.Eis.SphConv.continuousOn_eis :
    ContinuousOn (fun x : ℂ × GA D (dblSp V) => eis V (Φ x.1) x.2) (rightOf (V.rank / 2) ×ˢ univ) := by sorry
