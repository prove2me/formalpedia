-- Prove2me | Theorems.hex_f1.hex_ed.Thm_GlobalTheory_CoefDuty_MemberO_contains_fixZ
-- name    : GlobalTheory.CoefDuty.MemberO.contains_fixZ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:59:14.797311+00:00
-- url     : https://prove2.me/theorems/f1ed46cf-81a8-5d42-b950-369dce885e77
-- title:
--   Member O: contains fix Z
-- statement:
--   The Member O construction uses the contains fix Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContainsAfterLocalization.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContainsAfterLocalization.lean#L40-L50

import Mathlib
import Definitions.hex_95.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BuiltEx
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContainsAfterLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.MemberO
set_option maxHeartbeats 1000000

theorem GlobalTheory.CoefDuty.MemberO.contains_fixZ {D : D7} {cf : CharFrame D} {jE : D.host.E →+* Qb} {A : SideA D cf jE} {M : MtFam D} {C : NChoice D}
    {tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E} {big : D.what₂.places.Pl → Finset ℂ} {L : LocAll (lay0 D)}
    (hL : Built A M C tup big L) (i : L.X.nd.Loc) :
    Contains L.lay.fixZ.nd L.lay.fixZ.naut i ↑(big (L.X.nd.w i)) := by sorry
