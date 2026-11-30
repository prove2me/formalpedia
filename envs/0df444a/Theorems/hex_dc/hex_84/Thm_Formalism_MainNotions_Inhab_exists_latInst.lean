-- Prove2me | Theorems.hex_dc.hex_84.Thm_Formalism_MainNotions_Inhab_exists_latInst
-- name    : Formalism.MainNotions.Inhab.exists_latInst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:35:10.655261+00:00
-- url     : https://prove2.me/theorems/dc844016-c09b-530e-9478-e17943b37b6e
-- title:
--   Inhab: exists lat Inst
-- statement:
--   The Inhab construction uses the exists lat Inst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLatInst.lean#L104-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLatInst.lean#L104-L118

import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Definitions.hex_3d.hex_df.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.BasicNotions.Examples₂
variable (D : D7) (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0) (sc : Scale) (eOf : ℕ → ℕ)

theorem Formalism.MainNotions.Inhab.exists_latInst {L : SizeData₂ (recB D h0 sc eOf)} (X : G.Inst (recB D h0 sc eOf) L) (K : G.Consts) (hbs : X.bs = bsA)
    (hsc : L.sc = sc)
    (hf : ∀ j ∈ SizeData₂.lifts (recB D h0 sc eOf), ∀ (τ : (recB D h0 sc eOf).what₂.Tau) (z : Bool × G.HH (recB D h0 sc eOf)),
      ((recB D h0 sc eOf).eTau τ : (recB D h0 sc eOf).R.GG) = G.plGG (recB D h0 sc eOf) z →
        G.fill X (G.bL L) j z = wj (recB D h0 sc eOf) j τ)
    (hl : ∀ u w, L.lenMN u w = 0)
    (c : ℕ) (c_le : (c : ℝ) ≤ G.cG L) (hcl : L.Sc + (((recB D h0 sc eOf).R.k : ℝ) - 1) / 2 ≤ c)
    (hoff : ∀ u τ, ((recB D h0 sc eOf).eTau τ : (recB D h0 sc eOf).R.GG) ∉ (recB D h0 sc eOf).host.topPlaces →
      ∀ i : Fin (recB D h0 sc eOf).R.k,
        |((((recB D h0 sc eOf).hcW u τ).u i : ℚ) : ℝ) - ((((recB D h0 sc eOf).R.k : ℝ) - 1) / 2 - (i.1 : ℝ))| ≤ c)
    (hw1 : ∀ τ, (c : ℝ) ≤ wj (recB D h0 sc eOf) 1 τ - G.kaJ (recB D h0 sc eOf) 1) :
    ∃ Y : G.LatInst (recB D h0 sc eOf), G.LatTied (tiesB D h0 sc eOf) X Y ∧ ∀ w, G.LatticeLengthsAtPlace X Y K w := by sorry
