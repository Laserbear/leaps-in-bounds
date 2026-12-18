import BookExtension.QuadraticRatioData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowRatioLoc1 : List (Cap × ℕ) := [
    (⟨0, 1, 3194497888⟩, 0x80007f4c80b4800080007f4c80b48000),
    (⟨0, 1, 8406414271⟩, 0x80647fe57fe58017800b801b801b7fe8),
    (⟨0, 1, 332399482208⟩, 0x80647ffd7ffd7ff1801f800380038001),
    (⟨1, 2, 5579971934⟩, 0x7fa7804c801a7fd47f9c7fe6800b8011),
    (⟨0, 1, 35747355196⟩, 0x7f9c800c800c7ff380077ff47ff4800d),
    (⟨1, 2, 2487102665⟩, 0x7e9d811380597f737e0c7fa780288048),
    (⟨0, 1, 2947971404⟩, 0x81f47fea7fea7fe88088801680167ff0),
    (⟨0, 1, 6919443450⟩, 0x81f47fbd7fbd80707e70804380437fba),
    (⟨1, 2, 212754553⟩, 0x818a7eb97f7b808e81f480857fd97fb7),
    (⟨1, 2, 828297147⟩, 0x814b7ec87f95807a81f4806b7fe77fbf),
    (⟨0, 1, 723617445⟩, 0x81f4803680367f4481c07fca7fca8043)]

def chunkRatioLoc10 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 1) rowRatioLoc1 x y z).lo)

def chunkRatioLoc11 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 1) rowRatioLoc1 x y z).mid)

def chunkRatioLoc12 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 1) rowRatioLoc1 x y z).hi)

end BookExtension.Flags
