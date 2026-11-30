-- Prove2me | Theorems.hex_f7.hex_b5.Thm_Formalism_L2_Pj_l2_independent_two_spaces
-- name    : Formalism.L2.Pj.l2_independent_two_spaces
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:25:21.881025+00:00
-- url     : https://prove2.me/theorems/f7b5e544-e156-4099-8216-d691baf8030e
-- title:
--   Pj: l2 independent two spaces
-- statement:
--   The Pj construction uses the l2 independent two spaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/InvProofs.lean#L41-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/InvProofs.lean#L41-L59

import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Pj.l2_independent_two_spaces (hL : L2Independence D) (Q : Par D) (j : ℕ) (U U' : ∀ σ : Q.c.F →+* ℂ, Unf (Q.Xo j) Q.c σ D.R.r)
    (hU : ∀ σ, GoodEmb Q.c σ → IsUnf (U σ)) (hU' : ∀ σ, GoodEmb Q.c σ → IsUnf (U' σ))
    (σ : Q.c.F →+* ℂ) (hσ : GoodEmb Q.c σ) (V1 V2 : HSp D) (hV1 : V1 = D.sp.W j) (hV2 : V2 = D.sp.W j)
    (Kf1 : Subgroup (GA D V1)) (Kf2 : Subgroup (GA D V2))
    (hK1 : IsLevelK V1 (D.host.g 0 * D.host.g 1) Kf1) (hK2 : IsLevelK V2 (D.host.g 0 * D.host.g 1) Kf2)
    (hF : FinVol V1)
    (dict : GA D V1 → Σ k, Frame ((U σ).X k).Ψ D.R.r) (dict' : GA D V2 → Σ k, Frame ((U' σ).X k).Ψ D.R.r)
    (mu : GA D V1 → ℂ) (mu' : GA D V2 → ℂ)
    (hd : ∃ th hr, (∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) ∧ DictIsUnif V1 dict Kf1 th hr)
    (hd' : ∃ th hr, (∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) ∧ DictIsUnif V2 dict' Kf2 th hr)
    (hm : MuUnit V1 dict mu) (hm' : MuUnit V2 dict' mu') (hc : Continuous mu) (hc' : Continuous mu')
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hdom : Dom a n)
    (hl : JMemL2 V1 σ (rdC U σ a n) dict mu) (hl' : JMemL2 V2 σ (rdC U' σ a n) dict' mu')
    (f : Rul (Q.Xo j) Q.c) (hf : f ∈ cusp (Q.Xo j) Q.c U a n) (hf' : f ∈ cusp (Q.Xo j) Q.c U' a n) :
    l2C U σ V1 dict mu (xiR D) a n hl f = l2C U' σ V2 dict' mu' (xiR D) a n hl' f := by sorry
