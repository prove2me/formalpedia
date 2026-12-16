-- Prove2me | Theorems.hex_f6.hex_0f.Thm_GlobalTheory_ShFam_AsmCheck_wt_wtOfN
-- name    : GlobalTheory.ShFam.AsmCheck.wt_wtOfN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:11:41.520953+00:00
-- url     : https://prove2.me/theorems/f60f071e-82ae-5515-95f2-6ff8dbc5f571
-- title:
--   Asm Check: wt wt Of N
-- statement:
--   The Asm Check construction uses the wt wt Of N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingCompatHeq.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingCompatHeq.lean#L98-L114

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.AsmCheck
variable {D : D7} {A : Amb D}
variable {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) (L : CmList A) (C : CxSt D.what₂.LL)

theorem GlobalTheory.ShFam.AsmCheck.wt_wtOfN {i : ℕ} (w : WeightFamilies.Wt D i) (hp : S.Dw.p = (D.R.sigW i).1) (hq : S.Dw.q = (D.R.sigW i).2) :
    S.wt L (wtOfN N w) = GlobalTheory.AllWt.weightOf S.Dw (fun x => (wtA w x : ℤ)) ((w.n / 2 : ℕ) : ℤ) := by sorry
