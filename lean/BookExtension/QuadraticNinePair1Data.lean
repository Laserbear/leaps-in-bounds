import BookExtension.QuadraticNineData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowNinePair1 : List (ℕ × ℕ) := [
    (18696926052, 0x7f4c802580227ff180007fe67ffb8004800080007fe78005800080008000800280377ff57ff680048000800580007fff8000800080057fff8000800080008000),
    (16243773903, 0x800080787f88800080007ff8800080058000800080087ffb8000800080008000800080017fff800080007ffe800080018000800080027fff8000800080008000),
    (4602888873, 0x80787ff67ff6802c80007ff280027ffe800080007ff27ffe800080008000800280627fec7fec7fe380007ffe7ffc8005800080007ffe80058000800080007fff),
    (3714309, 0x7ffb7fde80217fff800080688000803b800080007f997fc580008000800080008000805a7fa7800180007f8880007ff980008000807880068000800080008000)]

def chunkNinePair10 : ℕ → Packet :=
  fourthGroup 2 E5_3 E5_4 E5_5 (E5_2[1]?.getD []) (fun x y z l => (twoQuads rayNine 2 rowNinePair1 x y z l).lo)

def chunkNinePair11 : ℕ → Packet :=
  fourthGroup 2 E5_3 E5_4 E5_5 (E5_2[1]?.getD []) (fun x y z l => (twoQuads rayNine 2 rowNinePair1 x y z l).mid)

def chunkNinePair12 : ℕ → Packet :=
  fourthGroup 2 E5_3 E5_4 E5_5 (E5_2[1]?.getD []) (fun x y z l => (twoQuads rayNine 2 rowNinePair1 x y z l).hi)

end BookExtension.Flags
