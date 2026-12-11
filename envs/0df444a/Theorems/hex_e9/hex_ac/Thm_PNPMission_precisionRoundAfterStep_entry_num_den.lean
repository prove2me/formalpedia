-- Prove2me | Theorems.hex_e9.hex_ac.Thm_PNPMission_precisionRoundAfterStep_entry_num_den
-- name    : PNPMission.precisionRoundAfterStep_entry_num_den
-- status  : Proved
-- author  : @intro_user0204
-- created : 2026-12-11T12:15:18.411006+00:00
-- url     : https://prove2.me/theorems/e9ace964-1c1f-5a6b-9912-5d5d572d3582
-- title:
--   Entry sizes of one rounded ellipsoid step, bounded by grid and mass
-- statement:
--   The theorem analyses **one step** of the rational ellipsoid method used for the semidefinite-programming side of the $P$ versus $NP$ mission. Fix a dimension $k$ and let $c, a \in \mathbb{Q}^{k}$ be the centre and the coefficient vector of the current slice, and let $L \in \mathbb{Q}^{k \times k}$ be the current quadratic form. Write
--   $$\mathrm{precisionRoundAfterStep}(c,a,L) = \mathrm{some}(D, (b,N)),$$
--   i.e. the step first forms the exact rational successor state and then rounds it to a dyadic grid of resolution $D \in \mathbb{N}$, producing a rounded centre $b \in \mathbb{Q}^{k}$ and a rounded matrix $N \in \mathbb{Q}^{k \times k}$.
--
--   Then for **every** entry $N_{ij}$ of the rounded matrix,
--   $$\operatorname{den}(N_{ij}) \;\le\; \operatorname{den}\bigl(\mathrm{roundGrowthQ}(k)\bigr)\cdot D,$$
--   and, writing $\operatorname{num}(\cdot)$ for the integer numerator of a rational in lowest terms,
--   $$\operatorname{num}(N_{ij}) \;\le\; \operatorname{num}\bigl(\mathrm{roundGrowthQ}(k)\bigr)\cdot\Bigl(\bigl\lceil \operatorname{mMass}\bigl(\mathrm{rationalNextMatrix}(a,L)\bigr)\cdot D \bigr\rceil + 1\Bigr).$$
--
--   Here $\operatorname{mMass}(A) = \sum_{i,j} |A_{ij}|$ is the **mass** of a rational matrix: the sum of the absolute values of its entries. Thus $\operatorname{mMass}\bigl(\mathrm{rationalNextMatrix}(a,L)\bigr)$ is the mass of the *unrounded* exact rational successor of the step. The factor $\mathrm{roundGrowthQ}(k)$ is the exact rational multiplier of the rounding step, defined from the step tolerance $\mathrm{roundTolerance}(k) = 1/\bigl(32\,k^{3}(k+1)\bigr)$ by $\mathrm{roundGrowthQ}(k) = 1 + 2k^{2}\,\mathrm{roundTolerance}(k)$; it is the scalar by which the grid-rounded matrix is rescaled to form $N$.
--
--   The estimate is purely **structural**: it controls the representation size (denominator and numerator) of each entry of the rounded state using only the grid resolution $D$ and the mass of the unrounded state. It deliberately does **not** assert any polynomial bound in the input dimension $k$, and it does not bound the sizes of the input data $c, a, L$ themselves. In particular, this is a statement about **a single rounded ellipsoid step**; it is not a global bit-complexity bound, nor a claim about the running time of a Turing machine (no TM2 or polynomial-time claim is made here).
-- source:
--   https://prove2.me/missions/P_vs_NP_from_MAX-XOROR_gap_hardness and the author's repo prove2me/mission_goal/Theorems/Lemmas/{EllipsoidPrecision,EllipsoidStateRounding,RationalGrid,RationalMatrixMass}.lean (github.com/frankvegadelgado/pnp, branch p-versus-np).

import Definitions.hex_21.hex_5c.Def_PNPMission_SDP_RationalEllipsoidStep
import Definitions.hex_32.hex_3b.Def_PNPMission_SDP_RationalGrid
import Definitions.hex_4b.hex_f8.Def_PNPMission_SDP_EllipsoidPrecision
import Definitions.hex_a3.hex_98.Def_PNPMission_SDP_SdpOutputRounding
open Matrix PNPMission.RationalSqrt PNPMission.RationalGrid PNPMission.BHPZLink
open PNPMission.Ellipsoid PNPMission.RationalMatrixMass

theorem PNPMission.precisionRoundAfterStep_entry_num_den
    {k : ℕ} (c a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ)
    (D : ℕ) (b : Fin k → ℚ) (N : Matrix (Fin k) (Fin k) ℚ)
    (h : PNPMission.Ellipsoid.precisionRoundAfterStep c a L = some (D, (b, N)))
    (i j : Fin k) :
    (N i j).den ≤ (PNPMission.Ellipsoid.roundGrowthQ k).den * D ∧
    (N i j).num.natAbs ≤ (PNPMission.Ellipsoid.roundGrowthQ k).num.natAbs *
      (Nat.ceil (PNPMission.RationalMatrixMass.mMass
        (PNPMission.Ellipsoid.rationalNextMatrix a L) * D) + 1) := by sorry
