-- Prove2me | Theorems.hex_db.hex_6a.Thm_Formalism_MainNotions_N_KOrb_cycMatch
-- name    : Formalism.MainNotions.N.KOrb.cycMatch
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:44:21.458607+00:00
-- url     : https://prove2.me/theorems/db6a647f-511b-57da-95f7-a2ba089a51fa
-- title:
--   KOrb: cyc Match
-- statement:
--   The KOrb construction uses the cyc Match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L317-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L317-L338

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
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
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)

theorem Formalism.MainNotions.N.KOrb.cycMatch [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
    [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [IsDiscreteValuationRing (D.nd.O i)] {w : ℕ}
    {VT VT' : Type}
    [AddCommGroup VT] [Module (D.nd.O i) VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT]
    [ContinuousSMul (D.nd.O i) VT]
    [AddCommGroup VT'] [Module (D.nd.O i) VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT']
    [ContinuousSMul (D.nd.O i) VT']
    (Dat : Formalism.RepresentationBoundsCohomology.LOC.LatData (D.nd.O i) ↥(Γn i dc w) VT VT')
    (hε : ∀ g : ↥(Γn i dc w), Dat.ε g = epsU D.nd i (g : GE D.nd))
    (hn : K.plOf i dc w ∈ placesOver D.host.E (D.nd.l i)) :
    KBKa.CycMatch Dat (eK (D.nbr i _ hn)) (Br.iota D.nbr i _ hn) (Br.PD D.loc D.nbr i _ hn) := by sorry
