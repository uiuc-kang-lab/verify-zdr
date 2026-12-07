import unittest

from private_native_serial_pair import native_work


class NativeWindow(unittest.TestCase):
    def test_public_offer_price_and_whole_proxy_floor(self):
        for width in (177,4670,12438):
            price=53230+40*width
            self.assertEqual(native_work(width,[price,price+10])["other_proxy_instructions"],[0,10])
            with self.assertRaisesRegex(ValueError,"exceeds"):
                native_work(width,[price-1,price+5])
        with self.assertRaisesRegex(ValueError,"invalid"):
            native_work(12439,[1_000_000,1_000_000])


if __name__=="__main__":
    unittest.main()
