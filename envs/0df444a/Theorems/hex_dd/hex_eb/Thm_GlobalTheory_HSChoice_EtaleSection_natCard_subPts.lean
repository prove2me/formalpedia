-- Prove2me | Theorems.hex_dd.hex_eb.Thm_GlobalTheory_HSChoice_EtaleSection_natCard_subPts
-- name    : GlobalTheory.HSChoice.EtaleSection.natCard_subPts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:01:24.437871+00:00
-- url     : https://prove2.me/theorems/ddeb5968-f5e2-5076-8abc-149bb70e6540
-- title:
--   Etale Section: nat Card sub Pts
-- statement:
--   The Etale Section construction uses the nat Card sub Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqIsoSpecComp.lean#L29-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqIsoSpecComp.lean#L29-L87

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_3a.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TopSelfEqLengthOfSmooth_5266c0695389b5e2
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_2f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFinrankLeCardAlgHomAlgebraicClosureStatement
import Definitions.hex_cb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdPowOfZeros
import Definitions.hex_b8.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NullstellensatzPointOfSystem
import Definitions.hex_fc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqIsoSpecComp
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.HSChoice GlobalTheory.HSChoice.EtaleSection

theorem GlobalTheory.HSChoice.EtaleSection.natCard_subPts {k : Type} [Field k] (S : LinSys k) (I : S.Y.IdealSheafData) (hI : S.IsFiniteSub I)
    (Ω : Type) [Field Ω] [Algebra k Ω] :
    letI := algebraΓOfHom (I.subschemeι ≫ S.str)
    Nat.card (S.subPts I Ω) = Nat.card (Γ(I.subscheme, ⊤) →ₐ[k] Ω) := by sorry
