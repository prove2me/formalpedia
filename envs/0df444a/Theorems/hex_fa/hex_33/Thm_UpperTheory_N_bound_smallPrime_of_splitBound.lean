-- Prove2me | Theorems.hex_fa.hex_33.Thm_UpperTheory_N_bound_smallPrime_of_splitBound
-- name    : UpperTheory.N.bound_smallPrime_of_splitBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:22:41.623637+00:00
-- url     : https://prove2.me/theorems/fa330d94-db96-5f07-8540-c706d0f832ab
-- title:
--   N: bound small Prime of split Bound
-- statement:
--   The N construction uses the bound small Prime of split Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumRow.lean#L36-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumRow.lean#L36-L68

import Definitions.hex_5a.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowDef
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
import Definitions.hex_66.hex_03.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumSplit
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Definitions.hex_7f.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumRow
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N
variable {D : D7}

theorem UpperTheory.N.bound_smallPrime_of_splitBound (L : SizeData₂ D) (P : ParameterChoice' D L) (ρ : FamilyRepresentationConstants.RhoFam D) (hK : KillingConditions.KillAt ρ) (hSha : TwistedPlaces.ShaFinOdd D)
    (i : D.nd.Loc) (hTw : TwistedPlaces.TwLoc D i) (hs : D.nd.s0 i = RowSmall.sl D (D.nd.l i)) (π : D.nd.X i)
    (hπ : π ∈ D.nd.Zgood i) (dc : TruncatedSeriesCountingIdentities.Decl D i) (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ) {c : ℝ}
    (hc : 1 ≤ c) (he : (e' : ℝ) ≤ c * RowSmall.hB L * (RowSmall.sl D (D.nd.l i) : ℝ))
    (hc0 : ∀ u ∈ dc.col, (c0 u : ℝ) ≤ c * D.R.f * D.R.nV * RowSmall.abelian₂ L (D.nd.l i))
    (hW : ∀ u ∈ dc.col, (Br.h0W i u (ρ i) π : ℝ) ≤ c * D.R.r * D.R.f * D.R.nV * RowSmall.abelian₂ L (D.nd.l i))
    (hB : (cB : ℝ) ≤ c * D.R.t * D.R.f * D.R.nV * RowSmall.abelian₂ L (D.nd.l i))
    (hh : (h0 D.nd i dc.col : ℝ) ≤ c * RowSmall.abelian₂ L (D.nd.l i))
    (hz : ∀ v ∈ D.nd.Q i, D.nd.zeta i v ≠ 1) (hconds : EmbeddingTypes.ShaBoundTheoremB i (ρ i) π dc e' c0 cB) :
    Bd ρ i π (costC L (6 * c) (30 * c) (D.nd.l i)) := by sorry
