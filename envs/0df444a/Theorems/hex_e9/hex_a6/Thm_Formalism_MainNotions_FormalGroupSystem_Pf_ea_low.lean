-- Prove2me | Theorems.hex_e9.hex_a6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_low
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_low
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:06:53.951448+00:00
-- url     : https://prove2.me/theorems/e9a6eb41-efb3-533c-8cf6-1097b932d1e9
-- title:
--   Pf: ea low
-- statement:
--   The Pf construction uses the ea low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean#L137-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean#L137-L151

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_low (D : Formalism.BasicNotions.D7) (Y : Pend X) (hS : ea_RestSU X Y) (hA : admitted D X Y) (v : X.Pl) (j : ℕ)
    (P : X.ColCh j → MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ)) (g : ℝ)
    (hK : ∀ (K' : Type) [Field K'] [Algebra (K0 p) K'] (R' : Subring K') (vp : K')
      (F : MvPowerSeries (X.ZA j) K'), ea_Cls X j v K' R' vp F → ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
      ea_geR p R' (MvPolynomial.coeff n (applyD (P I) F)) g) :
    ∀ U : MvPowerSeries (X.EA j ⊕ X.EA j) Y.Kc, IntR Y.Oc (inParamK p Y.Kc U) →
      ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
        Y.geC (MvPolynomial.coeff n (applyD (P I)
          (X.ThZA Y.Kc j (MvPowerSeries.map (algebraMap (K0 p) Y.Kc) (expS p (-Y.PhAt j v)) * U)))) g := by sorry
