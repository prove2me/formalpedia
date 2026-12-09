-- Prove2me | Theorems.hex_e2.hex_32.Thm_GlobalTheory_EqCovol_covol_eq_of_isUnf
-- name    : GlobalTheory.EqCovol.covol_eq_of_isUnf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:24:03.488481+00:00
-- url     : https://prove2.me/theorems/e232b62d-efb5-5054-a6d2-cd7e4e4be31a
-- title:
--   Eq Covol: covol eq of is Unf
-- statement:
--   The Eq Covol construction uses the covol eq of is Unf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexUniformisationComponentsCovolumeEq.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexUniformisationComponentsCovolumeEq.lean#L13-L26

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_48.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFullLevelGroupDataSameCovolumeStatement
import Definitions.hex_f7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransportSelfDualDataOneHermitianSpaceStatement
import Definitions.hex_e7.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeEqSelfDualLatticesSameHermitianSpaceStatement
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationComponentsCovolumeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.EqCovol

theorem GlobalTheory.EqCovol.covol_eq_of_isUnf : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l) (c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ r), Formalism.L2.PjFree.GoodEmb c σ → Formalism.L2.PjFree.IsUnf U → (∀ p : ℕ, p.Prime → l.GoodAt p) → 1 ≤ Dw.p → 1 ≤ Dw.q → ∀ k k' : U.Comp, GlobalTheory.TrueCx.covol (U.X k) = GlobalTheory.TrueCx.covol (U.X k') := by sorry
