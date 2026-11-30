-- Prove2me | Theorems.hex_e7.hex_5c.Thm_Formalism_L2_Fam_ThC_real_eq_sqrt_sign_sqrt
-- name    : Formalism.L2.Fam.ThC.real_eq_sqrt_sign_sqrt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:43:32.771932+00:00
-- url     : https://prove2.me/theorems/e75c3a9d-d54d-5f3b-9ed3-8075b4e9863a
-- title:
--   Th C: real eq sqrt sign sqrt
-- statement:
--   The Th C construction uses the real eq sqrt sign sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCOB.lean#L149-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCOB.lean#L149-L153

import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] (V : HSpace E) (δ : E) (hδ : star δ = -δ) (hδ0 : δ ≠ 0)

theorem Formalism.L2.Fam.ThC.real_eq_sqrt_sign_sqrt (l : ℝ) (hl : l ≠ 0) : (l : ℂ) = star ((Real.sqrt |l| : ℝ) : ℂ) * (if decide (0 < l) = true then 1 else -1) *
    ((Real.sqrt |l| : ℝ) : ℂ) := by sorry
