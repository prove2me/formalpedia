-- Prove2me | Theorems.hex_f9.hex_1b.Thm_GlobalTheory_BigOn_exists_coreTies_of_zeroFreeRegion
-- name    : GlobalTheory.BigOn.exists_coreTies_of_zeroFreeRegion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:56:53.366436+00:00
-- url     : https://prove2.me/theorems/f91b5f04-640b-5f08-97c4-b5204a2f6aa6
-- title:
--   Big On: exists core Ties of zero Free Region
-- statement:
--   The Big On construction uses the exists core Ties of zero Free Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoreTiesOfHyp.lean#L119-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoreTiesOfHyp.lean#L119-L136

import Mathlib
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCoreJOfChiOKNoVol
import Definitions.hex_86.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotIsUnitNatCastPrimeRingOfIntegers
import Definitions.hex_41.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistPlacesAboveK
import Definitions.hex_18.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRichRecordOverChoices
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoreTiesOfHyp
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.RealIndexBound GlobalTheory.BigOn.Inhab
open GlobalTheory GlobalTheory.BigOn
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}

theorem GlobalTheory.BigOn.exists_coreTies_of_zeroFreeRegion : GlobalTheory.Mem.An.ExplZeta → GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne → GlobalTheory.Mem.An.ZeroCount →
    Formalism.ZeroFreeDirichlet.ZFRDirichlet → GlobalTheory.Mem.An.TZRat → GlobalTheory.Mem.An.PageThm → GlobalTheory.Mem.An.Jutila → GlobalTheory.Mem.An.QuadraticHeckeZeroEstimates → GlobalTheory.NT.RayField →
    ∀ x : ℝ, ∃ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm) (EX : ErrX D) (C : Formalism.L2.Host.CharFrame D)
      (J : CoreJ D), RecOK D x ∧ DV.KapDef D ∧ PageNum Tp x ∧ FieldSmall D L ∧
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.zeta (15 * classNumber D.host.E) ∈ FO D ∧
      (∀ y, ((C.del.1 y : ℂˣ) : ℂ) ∈ FO D) ∧ (∀ y, ((C.del'.1 y : ℂˣ) : ℂ) ∈ FO D) ∧
      (∃ Lc : LevCh D (Option Bool), Lc.C = C ∧ Lc.Is none ∧ Lc.xiH (some false) = C.del ∧ Lc.xiH (some true) = C.del' ∧
        (∃ PP ∈ Lc.Q (some false), ((D.host.pde : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) ∧
        ∃ PP ∈ Lc.Q (some true), ((D.host.pde' : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) ∧
      LawsJ J ∧ LawsCore J.toCore ∧ J.Q.Canon ∧ HalfEX J.toCore EX ∧ J.pb = C.P.pb ∧
      (∃ a : Algebra J.Q.c.F D.what₂.LL, @AlgTie D J a) ∧ IsParametersCompatibleWithCharFrame L EX J C := by sorry
