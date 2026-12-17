-- Prove2me | Theorems.hex_e3.hex_47.Thm_GlobalTheory_BdFnCompare_exists_r_le_at
-- name    : GlobalTheory.BdFnCompare.exists_r_le_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:25:52.52949+00:00
-- url     : https://prove2.me/theorems/e3478525-fc54-54fd-bb39-6a971f150aeb
-- title:
--   Bd Fn Compare: exists r le at
-- statement:
--   The Bd Fn Compare construction uses the exists r le at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeOfCompList.lean#L85-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeOfCompList.lean#L85-L112

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeOfCompList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam
open scoped Topology
open GlobalTheory GlobalTheory.BdFnCompare
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem GlobalTheory.BdFnCompare.exists_r_le_at (x x' : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ) :
    ∃ K : ℝ, ∀ y : CxPts (genStr s.T.Z) σ, ¬ LiesIn y (genBd s.T.Z) → x'.r σ y ≤ K * x.r σ y := by sorry
