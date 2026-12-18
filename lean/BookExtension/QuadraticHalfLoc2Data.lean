import BookExtension.QuadraticHalfData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowHalfLoc2 : List (Cap × ℕ) := [
    (⟨0, 2, 3445247680⟩, 0x823b7ff87cae80158091800c80087feb),
    (⟨1, 2, 33547378776⟩, 0x7f9c7fff7ffb80077ffb80077ff88000),
    (⟨1, 2, 24421694015⟩, 0x7f9c801d7fcc7ff87fcc7ff8800b8011),
    (⟨0, 2, 6369869936⟩, 0x7fbd80038064802b7f9c80197ffd7fe7),
    (⟨1, 2, 880788631⟩, 0x7fa7805380648016806480167fa77fd4),
    (⟨0, 2, 57647742543⟩, 0x7f9c7ffe8014801c7faf801180027ff6),
    (⟨1, 2, 6578830339⟩, 0x81f47fc1806a7ff6806a7ff6800d7fe9),
    (⟨1, 2, 6107304⟩, 0x7e0c7fd67fd0800e7fd0800e80048015),
    (⟨1, 2, 4120456153⟩, 0x81f48014806a7ff1806a7ff17ffe7fd5),
    (⟨1, 2, 571890617⟩, 0x7e0c80297ffb80447ffb80447f9c7fe0),
    (⟨1, 2, 917297978⟩, 0x81f4804e80437fde80437fde7ffd7ff1),
    (⟨0, 2, 418238180⟩, 0x7e0c7ff581447ff57faf7ffa800b800d),
    (⟨0, 2, 1111191038⟩, 0x80127fe67f4c7f4281f47f4a801a8074),
    (⟨1, 2, 346793010⟩, 0x7e0c7f517ff580257ff58025800c8013),
    (⟨0, 2, 1445623217⟩, 0x7e0c800a819d7fdb7fb77ff67ff6801e),
    (⟨0, 2, 204103438⟩, 0x8100801e7e567f7d81f47fbd7fe2802f)]

def chunkHalfLoc20 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 2) rowHalfLoc2 x y z).lo)

def chunkHalfLoc21 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 2) rowHalfLoc2 x y z).mid)

def chunkHalfLoc22 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 2) rowHalfLoc2 x y z).hi)

end BookExtension.Flags
