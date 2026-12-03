-- Prove2me | Theorems.hex_e4.hex_1d.Thm_Formalism_MainNotions_N_KOrb_eps_eq_chiQ
-- name    : Formalism.MainNotions.N.KOrb.eps_eq_chiQ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:44:26.45143+00:00
-- url     : https://prove2.me/theorems/e41dd800-9fcf-574b-8ada-440e4a6bc74f
-- title:
--   KOrb: eps eq chi Q
-- statement:
--   The KOrb construction uses the eps eq chi Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L219-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L219-L307

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KOrb
open Module Formalism.MainNotions.N.KHf Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i))

theorem Formalism.MainNotions.N.KOrb.eps_eq_chiQ (g : Br.G D.nbr i w hw) :
    ((eK (D.nbr i w hw) (algebraMap (D.nd.O i) (FractionRing (D.nd.O i))
      ((epsU D.nd i ((Br.iota D.nbr i w hw g : _) : GE D.nd) : (D.nd.O i)ˣ) : D.nd.O i)) :
        Br.LLw (D.nbr i w hw)) : Formalism.BasicNotions.Loc.Om (D.nd.l i)) =
      algebraMap ℚ_[D.nd.l i] (Formalism.BasicNotions.Loc.Om (D.nd.l i))
        (((D.loc (D.nd.l i)).χQ (g : Formalism.BasicNotions.Loc.GQ (D.nd.l i)) : ℚ_[D.nd.l i]ˣ) : ℚ_[D.nd.l i]) := by sorry
