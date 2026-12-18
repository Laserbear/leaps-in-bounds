import BookExtension.QuadraticUniformData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowUniformLoc1 : List (Cap × ℕ) := [
    (⟨0, 1, 895180054384⟩, 0x7f59800480047fef80b47ffc7ffc8007),
    (⟨0, 1, 3041114217⟩, 0x7f227ebe7ebe7fb37c7c814281427ff6),
    (⟨1, 2, 1428275908⟩, 0x7ff97fa17fec800c838480147f54801b),
    (⟨1, 2, 17417206921⟩, 0x82607e237fa57ff18384805b809f7f94),
    (⟨0, 1, 6514598125⟩, 0x838480ba80ba813f7fe77f467f467f81),
    (⟨1, 2, 2090293238⟩, 0x807e811b7ff6804b8384800a7e3a802e),
    (⟨1, 2, 17530586852⟩, 0x7cb6812780327f847c7c7fce80128075),
    (⟨1, 2, 14025370356⟩, 0x812a7f9d7fd87fcd838480287f8f7ff7),
    (⟨1, 2, 675512650⟩, 0x7c7c81cd80ac7e90808f7f547f9980ae),
    (⟨0, 1, 43053064711⟩, 0x838480178017814d7e417fe97fe97f5a),
    (⟨1, 2, 45429554192⟩, 0x808c7fd37fe6801d8088801a7fe97fef),
    (⟨0, 1, 538164079867⟩, 0x7f86800a800a8001808c7ff67ff68002),
    (⟨0, 1, 511249802078⟩, 0x7f7480108010803b80137ff07ff07fed)]

def chunkUniformLoc10 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 1) rowUniformLoc1 x y z).lo)

def chunkUniformLoc11 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 1) rowUniformLoc1 x y z).mid)

def chunkUniformLoc12 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 1) rowUniformLoc1 x y z).hi)

end BookExtension.Flags
