-- Prove2me | Theorems.hex_df.hex_f8.Thm_GlobalTheory_UPel_HT_Hecke_isGaloisCover_grpSchemeSquareProductMap
-- name    : GlobalTheory.UPel.HT.Hecke.isGaloisCover_grpSchemeSquareProductMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:40:14.874877+00:00
-- url     : https://prove2.me/theorems/dff81412-c3a2-52bb-88e9-dffe831d71a5
-- title:
--   Hecke: is Galois Cover grp Scheme Square Product Map
-- statement:
--   The Hecke construction uses the is Galois Cover grp Scheme Square Product Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGaloisCoverGrpSchemeSquareProductMap.lean#L48-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGaloisCoverGrpSchemeSquareProductMap.lean#L48-L108

import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_b6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGaloisCoverGrpSchemeSquareProductMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory.UPel.HT.Hecke.ProdGalois

theorem GlobalTheory.UPel.HT.Hecke.isGaloisCover_grpSchemeSquareProductMap : ∀ (S : Scheme.{0}) (A A' : Over S) [GrpObj A] [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A'] (G : Subgroup (𝟙_ (Over S) ⟶ A)) (ψ : A ⟶ A'), IsMonHom ψ → GlobalTheory.ZM.IsGaloisCover G (fun h => (GlobalTheory.UPel.HT.Hecke.transl h.1).left) ψ.left → GlobalTheory.ZM.IsGaloisCover (G × G) (fun h => (GlobalTheory.UPel.HT.Hecke.transl (lift h.1.1 h.2.1 : 𝟙_ (Over S) ⟶ G2 A)).left) (GlobalTheory.UPel.HT.Hecke.sq2 ψ) := by sorry
