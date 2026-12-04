-- Prove2me | Theorems.hex_f9.hex_44.Thm_GlobalTheory_RowPar_charpoly_red_eq
-- name    : GlobalTheory.RowPar.charpoly_red_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:41.727402+00:00
-- url     : https://prove2.me/theorems/f944628f-77ce-5ae0-9fb1-977615767722
-- title:
--   Row Par: charpoly red eq
-- statement:
--   The Row Par construction uses the charpoly red eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FillPreservesIdempotent.lean#L103-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FillPreservesIdempotent.lean#L103-L125

import Mathlib
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5d.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TrivialOnInertiaOfUnr_d5f82434e8467b70
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_ec.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricDiscreteSelfDualMultOneOfIsobaricSumMult
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FillPreservesIdempotent
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowPar
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain Filter
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂}
variable (A : NAut N)
variable {A}

theorem GlobalTheory.RowPar.charpoly_red_eq (hC : GlobalTheory.Published.ChebotarevDegreeOne) (hW : LocWIndepAt A) (hR : RedIndep A)
    {w : what₂.places.Pl} {σ : what₂.FT} {i i' : N.Loc} (h : N.w i = w) (h' : N.w i' = w)
    {Sig Sig' : List (Formalism.BasicNotions.Part A.CG)} {ρ : G H.E N.Om →* GL (Fin R.r) (N.O i)}
    {ρ' : G H.E N.Om →* GL (Fin R.r) (N.O i')} (h1 : HasParamW N A i σ Sig) (h2 : IsRepOfSig N A i Sig ρ)
    (h1' : HasParamW N A i' σ Sig') (h2' : IsRepOfSig N A i' Sig' ρ') (g : G H.E N.Om) :
    (ρ g : Matrix (Fin R.r) (Fin R.r) (N.O i)).charpoly.map (redAt A i h) =
      (ρ' g : Matrix (Fin R.r) (Fin R.r) (N.O i')).charpoly.map (redAt A i' h') := by sorry
