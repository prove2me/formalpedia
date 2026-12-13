-- Prove2me | Theorems.hex_ee.hex_57.Thm_Erdos910_Rudin_Plane_exists_disjoint_strips
-- name    : Erdos910.Rudin.Plane.exists_disjoint_strips
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:42.128077+00:00
-- url     : https://prove2.me/theorems/ee576cac-23e8-5f04-9257-670b75a07a8f
-- title:
--   Disjoint strips covering U ∩ V (Rudin 1.5 (d))
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). For sections $U$ and $V$ there are pairwise disjoint strips $V_1, \dots, V_n$ of $V$ with
--   $$U \cap V \subseteq V_1 \cup \dots \cup V_n,$$
--   such that whenever $Y$ is a strip of $V_m$, $Z$ is a strip of $U$, and every strip of $Z$ meets $Y$, then $Z \cap V_m = Z \cap Y$.
--
--   _Role:_ Rudin 1.5 (d), used in Lemma 2.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/DisjointStrips.lean#L388-L435

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_disjoint_strips (U V : Section Q) :
    ∃ (n : ℕ) (W : Fin n → Section Q), (∀ m, (W m).IsStrip V) ∧
      Pairwise (fun m m' => Disjoint (W m).carrier (W m').carrier) ∧
      U.carrier ∩ V.carrier ⊆ ⋃ m, (W m).carrier ∧
      ∀ m (Y Z : Section Q), Y.IsStrip (W m) → Z.IsStrip U →
        (∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) →
        Z.carrier ∩ (W m).carrier = Z.carrier ∩ Y.carrier := by sorry
