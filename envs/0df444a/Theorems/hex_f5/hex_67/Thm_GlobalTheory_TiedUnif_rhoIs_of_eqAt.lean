-- Prove2me | Theorems.hex_f5.hex_67.Thm_GlobalTheory_TiedUnif_rhoIs_of_eqAt
-- name    : GlobalTheory.TiedUnif.rhoIs_of_eqAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:39:18.5737+00:00
-- url     : https://prove2.me/theorems/f5671e38-c0e1-53b4-8256-b2685be971a6
-- title:
--   Tied Unif: rho Is of eq At
-- statement:
--   The Tied Unif construction uses the rho Is of eq At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L370-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L370-L389

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
variable {O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)}

theorem GlobalTheory.TiedUnif.rhoIs_of_eqAt (t : FWTie T R κ v₀) (he : R.models_HW) (hw : R.models_gW) (hc : R.grp_chiW) (hb : BarTie t)
    (hr : RhoGeo t O) (hu : JUnif T R κ v₀) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ)
    (h1 : GoodEmb T.Q.c (res T σ) → ∀ hV, EqAt T R κ (O i) (res T σ) hV (T.cE ((i : ℕ) + 1) (res T σ)))
    (h2 : ¬ GoodEmb T.Q.c (res T σ) → ∀ hV, EqAt T R κ (O i) (resC T σ) hV (T.cE ((i : ℕ) + 1) (resC T σ))) :
    RhoIs σ ((R.FW i).j σ) (R.HW i σ).e (actW R i σ) (R.FW i).chi (R.FW i).ρ := by sorry
