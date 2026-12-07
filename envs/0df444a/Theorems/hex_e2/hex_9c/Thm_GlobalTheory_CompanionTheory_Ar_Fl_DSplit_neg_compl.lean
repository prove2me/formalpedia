-- Prove2me | Theorems.hex_e2.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Fl_DSplit_neg_compl
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.DSplit.neg_compl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:29:53.81763+00:00
-- url     : https://prove2.me/theorems/e29c3b92-ebba-5e4c-9e90-21197e9fbe58
-- title:
--   DSplit: neg compl
-- statement:
--   The DSplit construction uses the neg compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PurePeriodLocalBasisExists.lean#L173-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PurePeriodLocalBasisExists.lean#L173-L193

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_c4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsIntegralPosDefPerturbationStatement
import Definitions.hex_cf.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormStableStatement
import Definitions.hex_84.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NegDefBlockOfPosDefStatement
import Definitions.hex_52.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsOrthogonalLocalBasisStatement
import Definitions.hex_d0.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDeterminantBoundStatement
import Definitions.hex_50.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramSignatureOrthogonalSplitStatement
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_de.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PeriodGramHermitianSignatureStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_8e.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PurePeriodLocalBasisExists
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.DSplit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.DSplit.neg_compl (D : Datum H) {g : ℕ} {ty : Fin g → (E →+* ℂ)} {P₀ : D.La →+ (Fin g → ℂ)} {p q : ℕ}
    (hP₀ : IsPeriod D ty P₀) (hty : IsTypeFn H p q ty) (hpq : p + q = D.p + D.q)
    (x : Fin p ⊕ Fin q → D.La) (hli : LinearIndependent (𝓞 E) x)
    (horth : ∀ a b, sesq D (x (.inl a)) (x (.inr b)) = 0) (τ : E →+* ℂ) (hτ : τ (H.rt : E) = H.rt0)
    (hpos : ((gramE D (x ∘ Sum.inl)).map fun a => Complex.I * τ a).PosDef) :
    (-((gramE D (x ∘ Sum.inr)).map fun a => Complex.I * τ a)).PosDef := by sorry
