-- Prove2me | Theorems.hex_f0.hex_8b.Thm_Formalism_IndefR_Eqv_integrableOn_comp_theta
-- name    : Formalism.IndefR.Eqv.integrableOn_comp_theta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:47:29.673325+00:00
-- url     : https://prove2.me/theorems/f08b6545-020b-538d-bd0c-a54d6190a47f
-- title:
--   Eqv: integrable On comp theta
-- statement:
--   The Eqv construction uses the integrable On comp theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IterPLin.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IterPLin.lean#L38-L44

import Definitions.hex_fb.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedContinuous
import Definitions.hex_0f.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IterPLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.integrableOn_comp_theta {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S T : HSp D}
    {F : WO S T → ℂ} (hF : IsThetaFunO ψ S T F) {m n : ℕ} (φ : Mx D m n → WO S T) (hφ : Continuous φ)
    {μ : Measure (Mx D m n)} {s : Set (Mx D m n)} (hs : μ s ≠ ⊤) :
    IntegrableOn (fun x => F (φ x)) s μ := by sorry
