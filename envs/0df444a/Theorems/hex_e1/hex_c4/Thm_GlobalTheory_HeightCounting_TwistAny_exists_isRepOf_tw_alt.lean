-- Prove2me | Theorems.hex_e1.hex_c4.Thm_GlobalTheory_HeightCounting_TwistAny_exists_isRepOf_tw_alt
-- name    : GlobalTheory.HeightCounting.TwistAny.exists_isRepOf_tw_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:33:38.265487+00:00
-- url     : https://prove2.me/theorems/e1c4e28c-8483-565b-9ba2-ff059dcb547f
-- title:
--   Twist Any: exists is Rep Of tw alt
-- statement:
--   The Twist Any construction uses the exists is Rep Of tw alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/ExistsIsRepOfTw.lean#L12-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/ExistsIsRepOfTw.lean#L12-L52

import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisRepOfCuspidal
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_ed.hex_4b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExistsIsRepOfTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.TwistAny
open Formalism.L2.NR

theorem GlobalTheory.HeightCounting.TwistAny.exists_isRepOf_tw_alt : GlobalTheory.Published.GlobalArtinReciprocity → ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : _root_.GlobalTheory.HeightCounting.CharFrameHostEmbedding D cf jE), GalEx D → ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (π : D.naut.CG D.R.r), D.naut.csd π → D.naut.ralg π → ∃ ρ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin D.R.r) (Qbar l), IsRepOf D l ι (D.naut.tw π D.naut.etaTinv) ((1 - (D.R.nV : ℝ)) / 2) ρ := by sorry
