-- Prove2me | Theorems.hex_e2.hex_a5.Thm_GlobalTheory_Triple_satake_identity_of_isTriple
-- name    : GlobalTheory.Triple.satake_identity_of_isTriple
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:15:59.31537+00:00
-- url     : https://prove2.me/theorems/e2a53992-9634-502b-9646-20c5cbb30c71
-- title:
--   Triple: satake identity of is Triple
-- statement:
--   The Triple construction uses the satake identity of is Triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOneOfIsOfFinOrderOfCharpoly.lean#L245-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOneOfIsOfFinOrderOfCharpoly.lean#L245-L247

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_42.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffProdOneSubCMulX
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ForallFieldIffForallSubgroup
import Definitions.hex_1d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfIsOfFinOrderOfCharpoly
import Theorems.hex_b4.hex_cd.Thm_GlobalTheory_Triple_IsTripleOf_sig_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction.Gen
open Formalism.L2.Host (HChar CharFrame)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE)
open GlobalTheory.TripleGal (UnrRho HkFrob)
variable {D : D7} {X : NTw D.R D.host D.what₂ D.LL0 D.nd} {i : X.Tw}
variable {C : CharFrame D} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {s : X.Sig i}
variable {Y : NExp D.R D.host D.what₂ D.LL0 D.nd X}

theorem GlobalTheory.Triple.satake_identity_of_isTriple (D : D7) (h : IsTriple D) :
    Formalism.MainNotions.BlochKatoReduction.Gen.adm8 D.ntw D.nexp ∧ GlobalTheory.TwSys.AllGood D.nexp ∧ D.nexp.sig_all := by sorry
