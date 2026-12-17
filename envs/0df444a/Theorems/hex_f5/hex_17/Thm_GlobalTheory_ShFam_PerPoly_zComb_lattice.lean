-- Prove2me | Theorems.hex_f5.hex_17.Thm_GlobalTheory_ShFam_PerPoly_zComb_lattice
-- name    : GlobalTheory.ShFam.PerPoly.zComb_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:00:17.119103+00:00
-- url     : https://prove2.me/theorems/f517eb9c-9e3f-5288-abff-b8e3a6aeb2ff
-- title:
--   Per Poly: z Comb lattice
-- statement:
--   The Per Poly construction uses the z Comb lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsPolynomialGrowthLatticeVectorArc.lean#L68-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsPolynomialGrowthLatticeVectorArc.lean#L68-L90

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fb.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsArcLiftPeriodsTendstoSpan
import Definitions.hex_8d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousPeriodBasisAlongArcStatement
import Definitions.hex_9a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsPolynomialGrowthLatticeVectorArc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PerPoly

theorem GlobalTheory.ShFam.PerPoly.zComb_lattice {m g : ℕ} (lam : Fin m → Fin g → ℂ) (hli : LinearIndependent ℝ lam)
    (hsp : Submodule.span ℝ (Set.range lam) = ⊤) :
    Function.Injective (zComb lam) ∧ DiscreteTopology (zComb lam).range ∧
      Submodule.span ℝ (Set.range (zComb lam)) = ⊤ := by sorry
