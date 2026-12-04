-- Prove2me | Theorems.hex_e2.hex_d6.Thm_GlobalTheory_OneMapAll_geo_agree
-- name    : GlobalTheory.OneMapAll.geo_agree
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:55:25.147935+00:00
-- url     : https://prove2.me/theorems/e2d6f80b-692a-5755-84a6-6a5c07ddb303
-- title:
--   One Map All: geo agree
-- statement:
--   The One Map All construction uses the geo agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMapOfOfExtends.lean#L105-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMapOfOfExtends.lean#L105-L149

import Mathlib
import Definitions.hex_49.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinsMerge
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapAll
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
  Formalism.L2.DIV GlobalTheory.FieldBC Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.MainNotions Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {C : Core D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat D A C.Q.c.F} {i : Fin D.R.m}
variable {Tp : Type} {tup : Tp → T0}

theorem GlobalTheory.OneMapAll.geo_agree {t₀ : T0} (O : OMDat C R i Unit (fun _ => t₀)) (M : OMDat C R i Tp tup) (hle : O.c'.F ≤ M.c'.F)
    (hact : ActLev (Xo := C.Q.Xo ((i : ℕ) + 1)) C.Q.c M.lev2) {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} (hspan : ClassSumsSpan O κ)
    {cc cc' : (C.U ((i : ℕ) + 1) M.s0).Comp → ℂ} {z z' : G} {α β : ℂ} (q : AutQ (Wc D i))
    (h : ∀ g ∈ cuspOver O κ, (∃ x, O.Plc () x ∧ IsSum O () x g) →
      α * geo M cc z (rulBC hle g) q = β * geo M cc' z' (rulBC hle g) q) :
    ∀ f ∈ cuspOver M κ, α * geo M cc z f q = β * geo M cc' z' f q := by sorry
