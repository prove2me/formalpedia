-- Prove2me | Theorems.hex_f1.hex_f9.Thm_GlobalTheory_CompanionTheory_GoodCoeff_finite_quotient
-- name    : GlobalTheory.CompanionTheory.GoodCoeff.finite_quotient
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:43.284126+00:00
-- url     : https://prove2.me/theorems/f1f99e31-4b43-54ce-87c1-7bc226e8459e
-- title:
--   Good Coeff: finite quotient
-- statement:
--   The Good Coeff construction uses the finite quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/GoodOAdicCompleteCompactBasis.lean#L143-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/GoodOAdicCompleteCompactBasis.lean#L143-L163

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodCoeff
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
  [Algebra O LL] [IsFractionRing O LL] [TopologicalSpace LL] [T2Space LL] [IsTopologicalRing LL]

theorem GlobalTheory.CompanionTheory.GoodCoeff.finite_quotient (hop : IsOpen (Set.range (algebraMap O LL)))
    (hc : IsCompact (Set.range (algebraMap O LL))) {ϖ : O} (hϖ : Irreducible ϖ) :
    Finite (O ⧸ Ideal.span {ϖ}) := by sorry
