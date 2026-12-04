-- Prove2me | Theorems.hex_fc.hex_34.Thm_GlobalTheory_RationalValues_placeEx
-- name    : GlobalTheory.RationalValues.placeEx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:33:50.326317+00:00
-- url     : https://prove2.me/theorems/fc34a4b5-9c98-547f-b9d0-e21c1be703c6
-- title:
--   Rational Values: place Ex
-- statement:
--   The Rational Values construction uses the place Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntValuationEqOfMem.lean#L333-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntValuationEqOfMem.lean#L333-L347

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.RationalValues
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
  Formalism.L2.Host Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)

theorem GlobalTheory.RationalValues.placeEx (i : Fin D.R.m) {K' : Type} [Field K'] (jL : D.what₂.LL →+* K') (σ' : K' →+* ℂ) (t : T0)
    {Cl : Type} [Fintype Cl] (h : Cl → GA D (Vc D i)) (c0' : VsV D i K' →ₛₗ[σ'] (R.cV i).W) {gramR c0R c0L}
    (hj : R.models_jV)
    (hT : Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ)
      (fun i τ => Bridge.lamLdef (Vc D i).rank ((i : ℕ) + 1) τ) gramR c0R c0L)
    (hc : CoefficientBaseChange R i jL σ' (c0L i) c0')
    (hL : R.toLevCh.Is A.μ0) (hW : R.grp_chiW) (hon : R.fam_pl_onto) (hmu : R.fam_muVal) :
    PlaceEx R i t h c0' := by sorry
