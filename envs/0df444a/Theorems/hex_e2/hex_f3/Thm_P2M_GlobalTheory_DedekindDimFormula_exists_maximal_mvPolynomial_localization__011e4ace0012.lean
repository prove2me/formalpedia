-- Prove2me | Theorems.hex_e2.hex_f3.Thm_P2M_GlobalTheory_DedekindDimFormula_exists_maximal_mvPolynomial_localization__011e4ace0012
-- name    : P2M_GlobalTheory_DedekindDimFormula_exists_maximal_mvPolynomial_localization__011e4ace0012
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:00:31.122866+00:00
-- url     : https://prove2.me/theorems/e2f3f17d-16be-5fc5-ae46-005dcddaed18
-- title:
--   P2 M Global Theory Dedekind Dim Formula exists maximal mv Polynomial localization  011e4ace0012: P2 M Global Theory Dedekind Dim Formula exists maximal mv Polynomial localization  011e4ace0012
-- statement:
--   The P2 M Global Theory Dedekind Dim Formula exists maximal mv Polynomial localization  011e4ace0012 construction uses the P2 M Global Theory Dedekind Dim Formula exists maximal mv Polynomial localization  011e4ace0012 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalMvPolynomialLocalization.lean#L52-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalMvPolynomialLocalization.lean#L52-L110

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightMaximalLePrimeAddDim
import Definitions.hex_04.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedComplementDimBound
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_16.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalMvPolynomialLocalization
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.DedekindDimFormula
open ReciprocityTheory.CA

theorem P2M_GlobalTheory_DedekindDimFormula_exists_maximal_mvPolynomial_localization__011e4ace0012 {o : Type} [CommRing o] (N : ℕ) (p : Ideal o) [p.IsMaximal] (𝔑 : Ideal (MvPolynomial (Fin N) o)) [𝔑.IsMaximal]
    (hc : 𝔑.comap (MvPolynomial.C : o →+* MvPolynomial (Fin N) o) = p) :
    ∃ (𝔑' : Ideal (MvPolynomial (Fin N) (Localization.AtPrime p))) (_ : 𝔑'.IsMaximal),
      𝔑'.comap (MvPolynomial.C : Localization.AtPrime p →+* _) =
        IsLocalRing.maximalIdeal (Localization.AtPrime p) ∧
      Nonempty (Localization.AtPrime 𝔑' ≃+* Localization.AtPrime 𝔑) ∧ 𝔑'.height = 𝔑.height := by sorry

alias «GlobalTheory».«DedekindDimFormula».«exists_maximal_mvPolynomial_localization'» := P2M_GlobalTheory_DedekindDimFormula_exists_maximal_mvPolynomial_localization__011e4ace0012
