import BookExtension.QuadraticNineData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowNineLoc2 : List (Cap × ℕ) := [
    (⟨1, 2, 34693905672⟩, 0x7f4c80087fdd80087fdd800880017fff),
    (⟨0, 2, 24329130606⟩, 0x80b480037f737fea806380047ffd7ffb),
    (⟨0, 2, 12743632881⟩, 0x80787ff47fec800d7fe97ffb800c7ffe),
    (⟨0, 2, 23700577986⟩, 0x80587ff37f88802180027ff5800d7fff),
    (⟨1, 2, 462473037⟩, 0x7f887fe47fa2801a7fa2801a800f7ffe),
    (⟨0, 2, 7286845752⟩, 0x8078800a7ffd7ff180397ffd7ff68001),
    (⟨1, 2, 580266117⟩, 0x7f88805980468000804680007ffd7fa0),
    (⟨1, 2, 28038606399⟩, 0x80787fe080218005802180057ffb7ffa),
    (⟨1, 2, 2899175715⟩, 0x7f887ffb7fcf80127fcf801280017ff6),
    (⟨1, 2, 1120216932⟩, 0x8000800080787fce7f88803280008000),
    (⟨0, 2, 7137800136⟩, 0x7fd280027fc2803d7f8880137ffe7ff3)]

def chunkNineLoc20 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 2) rowNineLoc2 x y z).lo)

def chunkNineLoc21 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 2) rowNineLoc2 x y z).mid)

def chunkNineLoc22 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 2) rowNineLoc2 x y z).hi)

end BookExtension.Flags
