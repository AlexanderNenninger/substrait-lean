WITH ranked AS (
    SELECT id, customer_id, amount,
           row_number() OVER (PARTITION BY customer_id ORDER BY amount DESC, id) AS rn
    FROM orders
)
SELECT id, customer_id, amount FROM ranked WHERE rn = 1
