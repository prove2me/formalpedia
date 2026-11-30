-- Prove2me | Theorems.hex_de.hex_35.Thm_GlobalTheory_CharDepth_isEigBasis_valExt
-- name    : GlobalTheory.CharDepth.isEigBasis_valExt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:43:02.415291+00:00
-- url     : https://prove2.me/theorems/de3586ce-7aaa-571c-8c7d-c37b26ea500f
-- title:
--   Char Depth: is Eig Basis val Ext
-- statement:
--   The Char Depth construction uses the is Eig Basis val Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmTypeDirectionsEigenbasisValuedIntegers.lean#L74-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmTypeDirectionsEigenbasisValuedIntegers.lean#L74-L91

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_0f.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextCoeffSecondLinear
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_f0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRingStatement
import Definitions.hex_d6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsIsEigenBasisStatement
import Definitions.hex_25.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsEigenBasisMapFlatBaseChangeStatement
import Definitions.hex_68.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CharDepth.EigExt

theorem GlobalTheory.CharDepth.isEigBasis_valExt : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (Ch : IntegralChartA3 Xo c T io y) (p : ℕ) [Fact p.Prime] (X : ValExt T p) (τO : (E →+* ℂ) → (𝓞 E →+* X.O)), IsTypes X io τO → ∀ τ : E →+* ℂ, IsEigBasis (fun a i => MvPowerSeries.map X.ι (Ch.actT a i)) (τO τ) (fun (i : Fin (Dw.mult τ)) j => X.ι (Ch.uvecT ⟨τ, i⟩ j)) ∧ Function.Surjective (res (fun (i : Fin (Dw.mult τ)) j => X.ι (Ch.uvecT ⟨τ, i⟩ j))) := by sorry
