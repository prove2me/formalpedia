-- Prove2me | Theorems.hex_ff.hex_b4.Thm_ssc_d1_frozen_entry
-- name    : ssc_d1_frozen_entry
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:20.713375+00:00
-- url     : https://prove2.me/theorems/ffb4f67f-992c-58fc-8363-90f8ec8d5138
-- title:
--   Entries retain their creation-time coordinates at every precision
-- statement:
--   The coordinates of a newly frozen entry at every later precision are exactly the creation-time representatives reduced to that precision. At its creation precision, reduction returns the given entry.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, immutable vertex entries. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_08.hex_9d.Def_SscRecursiveNetwork

theorem ssc_d1_frozen_entry {f : Polynomial ℤ} (mon : f.Monic) (pos : 0<f.natDegree) (ell p : ℕ) (x : Ssc.D1.modularTower f ell p) :
    let frozen := Ssc.D1.freezeEntry mon ell p x
    Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell frozen=x ∧
      ∀ q, ∀ j<ell, ∀ i<f.natDegree,
        Ssc.D1.towerCoordinate (mon.map _) ell (Ssc.D1.towerTransfer (Ssc.D1.residueHom q) f ell frozen) j i =
          ((Ssc.D1.towerCoordinate (mon.map _) ell x j i).val : ZMod (2^q)) := by sorry
