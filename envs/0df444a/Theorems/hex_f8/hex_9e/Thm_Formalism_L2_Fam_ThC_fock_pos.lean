-- Prove2me | Theorems.hex_f8.hex_9e.Thm_Formalism_L2_Fam_ThC_fock_pos
-- name    : Formalism.L2.Fam.ThC.fock_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:02:52.343323+00:00
-- url     : https://prove2.me/theorems/f89e746b-40c4-5992-851b-27fcd9abf541
-- title:
--   Th C: fock pos
-- statement:
--   The Th C construction uses the fock pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L221-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L221-L259

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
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
variable {D : D7}
variable {V W : HSp D}

theorem Formalism.L2.Fam.ThC.fock_pos {s : GA D V} {t : GA D W} (τ : D.what₂.Tau)
    (s4 : gramAt D V τ * (mt V s).map (cmpAt D τ) = (cptC V τ)ᴴ * cptC V τ ∧
      ∃ A' : Matrix (Fin V.rank) (Fin (V.sig (tauE D τ)).1 ⊕ Fin (V.sig (tauE D τ)).2) ℂ, A' * cptC V τ = 1)
    (t4 : gramAt D W τ * (mt W t).map (cmpAt D τ) = (cptC W τ)ᴴ * cptC W τ ∧
      ∃ A' : Matrix (Fin W.rank) (Fin (W.sig (tauE D τ)).1 ⊕ Fin (W.sig (tauE D τ)).2) ℂ, A' * cptC W τ = 1) (x : WA V W) :
    0 ≤ (cmpAt D τ (hHom V W x (actHom V W s t x))).re ∧
      ((cmpAt D τ (hHom V W x (actHom V W s t x))).re = 0 → x.map (cmpAt D τ) = 0) := by sorry
