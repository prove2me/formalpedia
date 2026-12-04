-- Prove2me | Theorems.hex_e7.hex_82.Thm_Formalism_L2_DIV_CyclotomicLifting_proj_eq
-- name    : Formalism.L2.DIV.CyclotomicLifting.proj_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:13:25.834266+00:00
-- url     : https://prove2.me/theorems/e7827d2f-f85a-5f9b-af88-4191ec14deaa
-- title:
--   Cyclotomic Lifting: proj eq
-- statement:
--   The Cyclotomic Lifting construction uses the proj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LiftLatLemmas.lean#L575-L656
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LiftLatLemmas.lean#L575-L656

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open CyclotomicLifting
open CyclotomicLifting

theorem Formalism.L2.DIV.CyclotomicLifting.proj_eq {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
    {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ} (h : BlockHyp B ℓ v0 s) (hH : B.OkH) :
    B.fE ℓ B.ZH * (B.Pq ℓ B.ZH * B.vPr ℓ) = B.vProj ℓ * spMat h.ok.comm h.ok.split := by sorry
