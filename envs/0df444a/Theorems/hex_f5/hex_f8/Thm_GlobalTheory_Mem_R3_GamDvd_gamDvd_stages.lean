-- Prove2me | Theorems.hex_f5.hex_f8.Thm_GlobalTheory_Mem_R3_GamDvd_gamDvd_stages
-- name    : GlobalTheory.Mem.R3.GamDvd.gamDvd_stages
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:34:33.136786+00:00
-- url     : https://prove2.me/theorems/f5f8a2fe-0605-526d-b685-d7d4f1773bc9
-- title:
--   Gam Dvd: gam Dvd stages
-- statement:
--   The Gam Dvd construction uses the gam Dvd stages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StabRatInjective.lean#L76-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StabRatInjective.lean#L76-L87

import Mathlib
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToLevelOfDvdTrueDGam
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StabRatInjective
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.GamDvd
attribute [local instance] starE
variable {B : Base} {px : PreX B.toPre} (I : TC B px) (hX : B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc B px → B.LL))
  (tr : TrI B px)

theorem GlobalTheory.Mem.R3.GamDvd.gamDvd_stages (Y : Stages) {px : PreX Y.B.toPre} (I : TC Y.B px) (l : I.Laws) (hC : Y.C = I.cols l) (hX : Y.B.fields.Ok)
    (U : Set I.ι) (Xg : Finset (Gc Y.B px → Y.B.LL)) (tr : TrI Y.B px) :
    (∀ (t : TupU I U) (c : ((famC I hX U Xg tr).A.fam.R t).S.Cl),
      Fintype.card (((famC I hX U Xg tr).A.fam.R t).S.Gam c) ∣ (Y.toD7.mem Y.toD7.u₀).C.DGam) ∧
    ∀ (j : Fin Y.B.R.m) (t : TupU I U) (c : ((famC I hX U Xg tr).A.fam.L j t).S.Cl),
      Fintype.card (((famC I hX U Xg tr).A.fam.L j t).S.Gam c) ∣ (Y.toD7.mem Y.toD7.u₀).C.DGam := by sorry
