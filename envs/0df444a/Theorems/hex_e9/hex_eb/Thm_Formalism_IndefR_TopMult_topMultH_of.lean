-- Prove2me | Theorems.hex_e9.hex_eb.Thm_Formalism_IndefR_TopMult_topMultH_of
-- name    : Formalism.IndefR.TopMult.topMultH_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:14:18.843148+00:00
-- url     : https://prove2.me/theorems/e9ebd044-40dc-57df-a568-e66a79458d2a
-- title:
--   Top Mult: top Mult H of
-- statement:
--   The Top Mult construction uses the top Mult H of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L511-L517
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L511-L517

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem Formalism.IndefR.TopMult.topMultH_of (R : RealDat D A Ks) (hcX : R.cX.Is) (hprX : IsDualPair R.θ R.MX R.cX R.prX)
    (hHX : R.models_HX) (hinf : IsInfFam R.θ) (hsm : AutFunDefIffSm D) (hsig : D.sp.X'.SigOK)
    (hdef : D.sp.X'.IsDefinite)
    (hani : ∀ (r : ℕ) (C : Matrix (Fin D.sp.X'.rank) (Fin r) D.host.E), ¬ IsIsoFrame D.sp.X' C)
    (hfd : ∀ τ, FiniteDimensional ℂ (R.MX.H τ)) (hst : SmStable R.MX) (hperf : Function.Bijective R.prX)
    (hU : ∀ t, OpenLev D.sp.X' (levEnv _ R.βX (R.datXt t)).J (levEnv _ R.βX (R.datXt t)).χ) :
    Formalism.IndefR.RecTie.TopMultH R := by sorry
